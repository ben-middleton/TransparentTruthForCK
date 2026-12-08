import TransparentTruthForCK.SentenceValues

namespace CK

/-- An integral commutative residuated lattice. -/
structure ResiduatedLattice (L : Type) extends FinitaryOps L where
  tensor : L → L → L
  le : L → L → Prop
  refl : ∀ a, le a a
  trans : ∀ {a b c}, le a b → le b c → le a c
  antisymm : ∀ {a b}, le a b → le b a → a = b
  least : ∀ a, le zero a
  greatest : ∀ a, le a one
  comm : ∀ a b, tensor a b = tensor b a
  unit : ∀ a, tensor one a = a
  assoc : ∀ a b c, tensor (tensor a b) c = tensor a (tensor b c)
  mono : ∀ {a b c d}, le a b → le c d → le (tensor a c) (tensor b d)
  resid : ∀ {a b c}, le (tensor a b) c ↔ le b (arrow a c)
  glb : ∀ {a b c}, le c (meet a b) ↔ le c a ∧ le c b
  lub : ∀ {a b c}, le (join a b) c ↔ le a c ∧ le b c

/-- The countable bounds used by the orthogonal-pair construction. -/
structure PositiveAlgebra (L : Type) extends ValueOps L, ResiduatedLattice L where
  countableGlb : ∀ {a f}, le a (infimum f) ↔ ∀ k, le a (f k)
  countableLub : ∀ {a f}, le (supremum f) a ↔ ∀ k, le (f k) a

namespace PositiveAlgebra
variable (B : PositiveAlgebra L)
def Orth (p : L × L) := B.le (B.tensor p.1 p.2) B.zero
abbrev Pair := {p : L × L // B.Orth p}

def pairOps : ValueOps (L × L) where
  zero := (B.zero,B.one)
  one := (B.one,B.zero)
  meet p q := (B.meet p.1 q.1,B.join p.2 q.2)
  join p q := (B.join p.1 q.1,B.meet p.2 q.2)
  arrow p q := (B.meet (B.arrow p.1 q.1) (B.arrow q.2 p.2),B.tensor p.1 q.2)
  infimum f := (B.infimum (fun k => (f k).1), B.supremum (fun k => (f k).2))
  supremum f := (B.supremum (fun k => (f k).1), B.infimum (fun k => (f k).2))

theorem swap_orth {p : L × L} (h : B.Orth p) : B.Orth (p.2,p.1) := by
  change B.le (B.tensor p.2 p.1) B.zero; rwa [B.comm]
theorem orth_one : B.Orth B.pairOps.one := by
  change B.le (B.tensor B.one B.zero) B.zero; rw [B.unit]; apply B.refl
theorem orth_zero : B.Orth B.pairOps.zero := B.swap_orth B.orth_one

theorem orth_meet {p q : L × L} (h : B.Orth p) (k : B.Orth q) :
    B.Orth (B.pairOps.meet p q) := by
  apply B.resid.mpr
  apply B.lub.mpr
  have lo := B.glb.mp (B.refl (B.meet p.1 q.1))
  exact ⟨B.resid.mp (B.trans (B.mono lo.1 (B.refl _)) h),
    B.resid.mp (B.trans (B.mono lo.2 (B.refl _)) k)⟩

theorem orth_join {p q : L × L} (h : B.Orth p) (k : B.Orth q) :
    B.Orth (B.pairOps.join p q) :=
  B.swap_orth (B.orth_meet (B.swap_orth h) (B.swap_orth k))

theorem orth_arrow {p q : L × L} (_ : B.Orth p) (hq : B.Orth q) :
    B.Orth (B.pairOps.arrow p q) := by
  let r := B.meet (B.arrow p.1 q.1) (B.arrow q.2 p.2)
  have hr : B.le r (B.arrow p.1 q.1) := (B.glb.mp (B.refl r)).1
  change B.le (B.tensor r (B.tensor p.1 q.2)) B.zero
  rw [← B.assoc, B.comm r]
  exact B.trans (B.mono (B.resid.mpr hr) (B.refl _)) hq

theorem orth_infimum {f : Nat → L × L} (h : ∀ k, B.Orth (f k)) :
    B.Orth (B.pairOps.infimum f) := by
  apply B.resid.mpr
  apply B.countableLub.mpr
  intro k
  apply B.resid.mp
  exact B.trans (B.mono (B.countableGlb.mp (B.refl _) k) (B.refl _)) (h k)

theorem orth_supremum {f : Nat → L × L} (h : ∀ k, B.Orth (f k)) :
    B.Orth (B.pairOps.supremum f) :=
  B.swap_orth (B.orth_infimum (f := fun k => ((f k).2,(f k).1)) (fun k => B.swap_orth (h k)))

def twist : ValueOps B.Pair where
  zero := ⟨_,B.orth_zero⟩
  one := ⟨_,B.orth_one⟩
  meet p q := ⟨_,B.orth_meet p.property q.property⟩
  join p q := ⟨_,B.orth_join p.property q.property⟩
  arrow p q := ⟨_,B.orth_arrow p.property q.property⟩
  infimum f := ⟨_,B.orth_infimum (fun i => (f i).property)⟩
  supremum f := ⟨_,B.orth_supremum (fun i => (f i).property)⟩

theorem unit_of_positive_one (p : B.Pair) (h : p.val.1 = B.one) : p = B.twist.one := by
  have orth := p.property
  change B.le (B.tensor p.val.1 p.val.2) B.zero at orth
  rw [h,B.unit] at orth
  exact Subtype.ext (Prod.ext h (B.antisymm orth (B.least _)))

theorem prime_unit (prime : ∀ f, B.supremum f = B.one → ∃ k, f k = B.one)
    (f : Nat → B.Pair) (h : B.twist.supremum f = B.twist.one) :
    ∃ k, f k = B.twist.one := by
  obtain ⟨k,hk⟩ := prime _ (congrArg (fun p : B.Pair => p.val.1) h)
  exact ⟨k,B.unit_of_positive_one _ hk⟩

end PositiveAlgebra
end CK
