import TransparentTruthForCK.PrimeFrame
import TransparentTruthForCK.Equations

namespace CK
namespace PositiveAlgebra
variable (B : PositiveAlgebra L)

private theorem meet_id {a b : L} (h : B.le b a) : B.meet a b = b :=
  B.antisymm (B.meet_right _ _) (B.glb.mpr ⟨h,B.refl _⟩)
private theorem arrow_one (a : L) : B.arrow B.one a = a :=
  B.antisymm (by simpa only [B.unit] using (B.resid.mpr (B.refl (B.arrow B.one a))))
    (B.resid.mp (by rw [B.unit]; apply B.refl))
private theorem below_ext {a b : L} (h : ∀ c, B.le c a ↔ B.le c b) : a = b :=
  B.antisymm ((h _).mp (B.refl _)) ((h _).mpr (B.refl _))
private theorem exchange (a b c : L) : B.tensor a (B.tensor b c) = B.tensor b (B.tensor a c) := by
  rw [← B.assoc,B.comm a b,B.assoc]

def dual (p : B.Pair) : B.Pair := ⟨_,B.swap_orth p.property⟩
def multiply (p q : B.Pair) : B.Pair := B.dual (B.twist.arrow p (B.dual q))
def pairLe (p q : B.Pair) := B.le p.val.1 q.val.1 ∧ B.le q.val.2 p.val.2

private theorem pair_comm (p q : B.Pair) : B.multiply p q = B.multiply q p := by
  apply Subtype.ext; apply Prod.ext (B.comm _ _)
  apply B.below_ext; intro x
  change B.le x (B.meet _ _) ↔ B.le x (B.meet _ _)
  rw [B.glb,B.glb]; exact and_comm

private theorem pair_unit (p : B.Pair) : B.multiply B.twist.one p = p := by
  apply Subtype.ext; apply Prod.ext (B.unit _)
  change B.meet (B.arrow B.one p.val.2) (B.arrow p.val.1 B.zero) = p.val.2
  rw [B.arrow_one]
  exact B.antisymm (B.meet_left _ _) (B.glb.mpr ⟨B.refl _, B.resid.mp p.property⟩)

private theorem pair_assoc (p q r : B.Pair) :
    B.multiply (B.multiply p q) r = B.multiply p (B.multiply q r) := by
  apply Subtype.ext; apply Prod.ext (B.assoc _ _ _)
  apply B.below_ext; intro t
  change B.le t (B.meet (B.arrow (B.tensor _ _) _) (B.arrow _ (B.meet _ _))) ↔
    B.le t (B.meet (B.arrow _ (B.meet _ _)) (B.arrow (B.tensor _ _) _))
  simp only [dual,B.glb,← B.resid,B.assoc,B.exchange,and_assoc]

private theorem pair_resid (p q r : B.Pair) :
    B.pairLe (B.multiply p q) r ↔ B.pairLe q (B.twist.arrow p r) := by
  change (B.le (B.tensor _ _) _ ∧ B.le _ (B.meet _ _)) ↔
    (B.le _ (B.meet _ _) ∧ B.le (B.tensor _ _) _)
  simp only [dual,B.glb,← B.resid,B.comm,and_assoc,and_comm,and_left_comm]

private theorem pair_refl (p : B.Pair) : B.pairLe p p := ⟨B.refl _,B.refl _⟩
private theorem pair_trans {p q r : B.Pair} (a : B.pairLe p q) (b : B.pairLe q r) :
    B.pairLe p r := ⟨B.trans a.1 b.1,B.trans b.2 a.2⟩

def twistAlgebra : PositiveAlgebra B.Pair where
  toValueOps := B.twist
  tensor := B.multiply
  le := B.pairLe
  refl := B.pair_refl
  trans := B.pair_trans
  antisymm a b := Subtype.ext (Prod.ext (B.antisymm a.1 b.1) (B.antisymm b.2 a.2))
  least := fun _ => ⟨B.least _,B.greatest _⟩
  greatest := fun _ => ⟨B.greatest _,B.least _⟩
  comm := B.pair_comm
  unit := B.pair_unit
  assoc := B.pair_assoc
  mono := by
    intro p q r s pq rs
    have right (x y z : B.Pair) (h : B.pairLe y z) : B.pairLe (B.multiply x y) (B.multiply x z) :=
      (B.pair_resid ..).mpr (B.pair_trans h ((B.pair_resid ..).mp (B.pair_refl (B.multiply x z))))
    apply B.pair_trans (right _ _ _ rs)
    rw [B.pair_comm p,B.pair_comm q]; exact right _ _ _ pq
  resid := B.pair_resid _ _ _
  glb := by
    intro p q r
    change (B.le _ (B.meet _ _) ∧ B.le (B.join _ _) _) ↔ _
    rw [B.glb,B.lub]
    exact ⟨fun ⟨⟨a,b⟩,c,d⟩ => ⟨⟨a,c⟩,b,d⟩,fun ⟨⟨a,c⟩,b,d⟩ => ⟨⟨a,b⟩,c,d⟩⟩
  lub := by
    intro p q r
    change (B.le (B.join _ _) _ ∧ B.le _ (B.meet _ _)) ↔ _
    rw [B.lub,B.glb]
    exact ⟨fun ⟨⟨a,b⟩,c,d⟩ => ⟨⟨a,c⟩,b,d⟩,fun ⟨⟨a,c⟩,b,d⟩ => ⟨⟨a,b⟩,c,d⟩⟩
  countableGlb := by
    intro p f; change (B.le _ (B.infimum _) ∧ B.le (B.supremum _) _) ↔ _
    rw [B.countableGlb,B.countableLub]
    exact ⟨fun ⟨a,b⟩ k => ⟨a k,b k⟩,fun h => ⟨fun k => (h k).1, fun k => (h k).2⟩⟩
  countableLub := by
    intro p f; change (B.le (B.supremum _) _ ∧ B.le _ (B.infimum _)) ↔ _
    rw [B.countableLub,B.countableGlb]
    exact ⟨fun ⟨a,b⟩ k => ⟨a k,b k⟩,fun h => ⟨fun k => (h k).1, fun k => (h k).2⟩⟩

theorem twist_neg (p : B.Pair) : B.twistAlgebra.neg p = B.dual p := by
  apply Subtype.ext; apply Prod.ext
  · change B.meet (B.arrow p.val.1 B.zero) (B.arrow B.one p.val.2) = p.val.2
    rw [B.arrow_one]; exact B.meet_id (B.resid.mp p.property)
  · change B.tensor p.val.1 B.one = p.val.1
    rw [B.comm,B.unit]

theorem twist_bounds (D : DistributiveBounds B.toValueOps B.le) :
    DistributiveBounds B.twist B.pairLe where
  sup := B.twistAlgebra.countableLub
  inf := B.twistAlgebra.countableGlb
  meet_sup := fun _ _ => Subtype.ext (Prod.ext (D.meet_sup ..) (D.join_inf ..))
  join_inf := fun _ _ => Subtype.ext (Prod.ext (D.join_inf ..) (D.meet_sup ..))

private def two (a b : L) (n : Nat) : L := if n = 0 then a else b
private theorem sup_two (a b : L) : B.supremum (two a b) = B.join a b := by
  apply B.antisymm
  · apply B.countableLub.mpr; intro n; cases n
    · exact B.join_left _ _
    · exact B.join_right _ _
  · have h := B.countableLub.mp (B.refl (B.supremum (two a b)))
    exact B.lub.mpr ⟨h 0,h 1⟩
private theorem two_map (f : L → L) (a b : L) : (fun k => f (two a b k)) = two (f a) (f b) := by
  funext k; cases k <;> rfl

theorem binary_distrib (D : DistributiveBounds B.toValueOps B.le) (x a b : L) :
    B.meet x (B.join a b) = B.join (B.meet x a) (B.meet x b) := by
  rw [← B.sup_two a b,D.meet_sup,two_map,B.sup_two]

theorem binary_prime (prime : ∀ f, B.supremum f = B.one → ∃ k, f k = B.one)
    (a b : L) (h : B.join a b = B.one) : a = B.one ∨ b = B.one := by
  obtain ⟨k,hk⟩ := prime (two a b) ((B.sup_two a b).trans h)
  cases k
  · exact Or.inl hk
  · exact Or.inr hk

theorem twist_frame_laws (nontrivial : B.one ≠ B.zero)
    (D : DistributiveBounds B.toValueOps B.le)
    (prime : ∀ f, B.supremum f = B.one → ∃ k, f k = B.one) :
    B.twistAlgebra.FrameHypotheses :=
  ⟨fun eq => nontrivial (congrArg (fun p : B.Pair => p.val.1) eq),
   B.twistAlgebra.binary_prime (B.prime_unit prime),
   fun a => by rw [B.twist_neg,B.twist_neg]; rfl,
   B.twistAlgebra.binary_distrib (B.twist_bounds D)⟩

/-- Construct all worlds, edges, neighborhoods and the truth interpretation
from the positive algebra of families used in the paper. -/
theorem standard_model (nontrivial : B.one ≠ B.zero) (solve : B.Solvable)
    (D : DistributiveBounds B.toValueOps B.le)
    (prime : ∀ f, B.supremum f = B.one → ∃ k, f k = B.one)
    (base : Nat → List Nat → B.Pair) :
    ∃ M : Model Nat B.twistAlgebra.PrimeFilter, StandardArithmetic M ∧ Transparent M ∧
      RootWitnesses M ∧ ∀ k, (¬ ∃ A : Sentence, Coding.code A = k) → M.tr k = empty := by
  have H := B.twist_frame_laws nontrivial D prime
  exact B.standard_model_of_representation base solve prime
    ((ResiduatedLattice.PrimeFilter.representation H).toRepresentation (B.twist_bounds D))

end PositiveAlgebra
end CK
