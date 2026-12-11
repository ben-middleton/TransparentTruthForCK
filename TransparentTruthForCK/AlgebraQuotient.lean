import TransparentTruthForCK.Algebra

namespace CK

/-- Operations on representatives may obey identities up to mutual comparison. -/
structure PreLattice (A : Type) extends FinitaryOps A where
  tensor : A → A → A
  le : A → A → Prop
  refl : ∀ a, le a a
  trans : ∀ {a b c}, le a b → le b c → le a c
  least : ∀ a, le zero a
  greatest : ∀ a, le a one
  comm : ∀ a b, le (tensor a b) (tensor b a)
  unit : ∀ a, le (tensor one a) a ∧ le a (tensor one a)
  assoc : ∀ a b c, le (tensor (tensor a b) c) (tensor a (tensor b c)) ∧
    le (tensor a (tensor b c)) (tensor (tensor a b) c)
  mono : ∀ {a b c d}, le a b → le c d → le (tensor a c) (tensor b d)
  resid : ∀ {a b c}, le (tensor a b) c ↔ le b (arrow a c)
  glb : ∀ {a b c}, le c (meet a b) ↔ le c a ∧ le c b
  lub : ∀ {a b c}, le (join a b) c ↔ le a c ∧ le b c

structure PreAlgebra (A : Type) extends ValueOps A, PreLattice A where
  countableGlb : ∀ {a f}, le a (infimum f) ↔ ∀ k, le a (f k)
  countableLub : ∀ {a f}, le (supremum f) a ↔ ∀ k, le (f k) a

namespace PreLattice
variable (P : PreLattice A)
def Eqv (a b : A) := P.le a b ∧ P.le b a
def setoid : Setoid A where
  r := P.Eqv
  iseqv := ⟨fun a => ⟨P.refl a,P.refl a⟩,fun h => ⟨h.2,h.1⟩,
    fun h k => ⟨P.trans h.1 k.1,P.trans k.2 h.2⟩⟩

abbrev Carrier := Quotient P.setoid
def embed (a : A) : P.Carrier := Quotient.mk _ a
noncomputable def rep (q : P.Carrier) : A := (Quotient.exists_rep q).choose
@[simp] theorem mk_rep (q : P.Carrier) : P.embed (P.rep q) = q := (Quotient.exists_rep q).choose_spec
theorem mk_eq {a b : A} : P.embed a = P.embed b ↔ P.Eqv a b :=
  ⟨fun h => Quotient.exact (s := P.setoid) h, fun h => Quotient.sound (s := P.setoid) h⟩

def order (a b : P.Carrier) : Prop := Quotient.liftOn₂ a b P.le (fun _ _ _ _ h k =>
  propext ⟨fun l => P.trans h.2 (P.trans l k.1),fun l => P.trans h.1 (P.trans l k.2)⟩)
theorem order_rep (x y : P.Carrier) : P.order x y ↔ P.le (P.rep x) (P.rep y) := by
  change _ ↔ P.order (P.embed _) (P.embed _); rw [P.mk_rep,P.mk_rep]

noncomputable def binary (op : A → A → A) (a b : P.Carrier) := P.embed (op (P.rep a) (P.rep b))
noncomputable def many {I : Type} (op : (I → A) → A) (f : I → P.Carrier) := P.embed (op (fun i => P.rep (f i)))

theorem binary_mk (op : A → A → A)
    (cong : ∀ {a b c d}, P.Eqv a b → P.Eqv c d → P.Eqv (op a c) (op b d)) (a b : A) :
    P.binary op (P.embed a) (P.embed b) = P.embed (op a b) :=
  P.mk_eq.mpr (cong (P.mk_eq.mp (P.mk_rep _)) (P.mk_eq.mp (P.mk_rep _)))

theorem many_mk {I : Type} (op : (I → A) → A)
    (mono : ∀ {f g}, (∀ i, P.le (f i) (g i)) → P.le (op f) (op g)) (f : I → A) :
    P.many op (fun i => P.embed (f i)) = P.embed (op f) := by
  have h i := P.mk_eq.mp (P.mk_rep (P.embed (f i)))
  exact P.mk_eq.mpr ⟨mono (fun i => (h i).1),mono (fun i => (h i).2)⟩

theorem binary_tensor (a b : A) : P.binary P.tensor (P.embed a) (P.embed b) = P.embed (P.tensor a b) :=
  P.binary_mk _ (fun h k => ⟨P.mono h.1 k.1,P.mono h.2 k.2⟩) a b
private theorem meet_mono {a b c d : A} (h : P.le a b) (k : P.le c d) : P.le (P.meet a c) (P.meet b d) := by
  have l := P.glb.mp (P.refl (P.meet a c))
  exact P.glb.mpr ⟨P.trans l.1 h,P.trans l.2 k⟩
theorem binary_meet (a b : A) : P.binary P.meet (P.embed a) (P.embed b) = P.embed (P.meet a b) :=
  P.binary_mk _ (fun h k => ⟨P.meet_mono h.1 k.1,P.meet_mono h.2 k.2⟩) a b
private theorem join_mono {a b c d : A} (h : P.le a b) (k : P.le c d) : P.le (P.join a c) (P.join b d) := by
  have l := P.lub.mp (P.refl (P.join b d))
  exact P.lub.mpr ⟨P.trans h l.1,P.trans k l.2⟩
theorem binary_join (a b : A) : P.binary P.join (P.embed a) (P.embed b) = P.embed (P.join a b) :=
  P.binary_mk _ (fun h k => ⟨P.join_mono h.1 k.1,P.join_mono h.2 k.2⟩) a b
private theorem arrow_mono {a b c d : A} (h : P.le b a) (k : P.le c d) : P.le (P.arrow a c) (P.arrow b d) :=
  P.resid.mp (P.trans (P.mono h (P.refl _)) (P.trans (P.resid.mpr (P.refl _)) k))
theorem binary_arrow (a b : A) : P.binary P.arrow (P.embed a) (P.embed b) = P.embed (P.arrow a b) :=
  P.binary_mk _ (fun h k => ⟨P.arrow_mono h.2 k.1,P.arrow_mono h.1 k.2⟩) a b

noncomputable def lattice : ResiduatedLattice P.Carrier where
  zero := P.embed P.zero
  one := P.embed P.one
  meet := P.binary P.meet
  join := P.binary P.join
  tensor := P.binary P.tensor
  arrow := P.binary P.arrow
  le := P.order
  refl := by rintro ⟨a⟩; exact P.refl a
  trans := by rintro ⟨a⟩ ⟨b⟩ ⟨c⟩; exact P.trans
  antisymm := by rintro ⟨a⟩ ⟨b⟩ ab ba; exact P.mk_eq.mpr ⟨ab,ba⟩
  least := by rintro ⟨a⟩; exact P.least a
  greatest := by rintro ⟨a⟩; exact P.greatest a
  comm := by rintro ⟨a⟩ ⟨b⟩; change P.binary _ (P.embed _) (P.embed _) = P.binary _ (P.embed _) (P.embed _)
             simp only [P.binary_tensor]; exact P.mk_eq.mpr ⟨P.comm ..,P.comm ..⟩
  unit := by rintro ⟨a⟩; change P.binary _ (P.embed _) (P.embed _) = P.embed _
             rw [P.binary_tensor]; exact P.mk_eq.mpr (P.unit a)
  assoc := by rintro ⟨a⟩ ⟨b⟩ ⟨c⟩
              change P.binary _ (P.binary _ (P.embed _) (P.embed _)) (P.embed _) = P.binary _ (P.embed _) (P.binary _ (P.embed _) (P.embed _))
              simp only [P.binary_tensor]; exact P.mk_eq.mpr (P.assoc a b c)
  mono := by rintro ⟨a⟩ ⟨b⟩ ⟨c⟩ ⟨d⟩ h k
             change P.order (P.binary _ (P.embed _) (P.embed _)) (P.binary _ (P.embed _) (P.embed _))
             simp only [P.binary_tensor]; exact P.mono h k
  resid := by rintro ⟨a⟩ ⟨b⟩ ⟨c⟩
              change P.order (P.binary _ (P.embed _) (P.embed _)) (P.embed _) ↔ P.order (P.embed _) (P.binary _ (P.embed _) (P.embed _))
              rw [P.binary_tensor,P.binary_arrow]; exact P.resid
  glb := by rintro ⟨a⟩ ⟨b⟩ ⟨c⟩
            change P.order (P.embed _) (P.binary _ (P.embed _) (P.embed _)) ↔ _
            rw [P.binary_meet]; exact P.glb
  lub := by rintro ⟨a⟩ ⟨b⟩ ⟨c⟩
            change P.order (P.binary _ (P.embed _) (P.embed _)) (P.embed _) ↔ _
            rw [P.binary_join]; exact P.lub

end PreLattice

namespace PreAlgebra
variable (P : PreAlgebra A)
theorem many_inf (f : Nat → A) : P.many P.infimum (fun i => P.embed (f i)) = P.embed (P.infimum f) :=
  P.many_mk _ (fun h => P.countableGlb.mpr (fun i => P.trans (P.countableGlb.mp (P.refl _) i) (h i))) f
theorem many_sup (f : Nat → A) : P.many P.supremum (fun i => P.embed (f i)) = P.embed (P.supremum f) :=
  P.many_mk _ (fun h => P.countableLub.mpr (fun i => P.trans (h i) (P.countableLub.mp (P.refl _) i))) f

noncomputable def algebra : PositiveAlgebra P.Carrier where
  toResiduatedLattice := P.lattice
  infimum := P.many P.infimum
  supremum := P.many P.supremum
  countableGlb := by
    intro a f; rw [← P.mk_rep a]
    change P.le (P.rep a) (P.infimum _) ↔ _
    rw [P.countableGlb]
    exact forall_congr' fun i => by rw [P.mk_rep]; exact (P.order_rep _ _).symm
  countableLub := by
    intro a f; rw [← P.mk_rep a]
    change P.le (P.supremum _) (P.rep a) ↔ _
    rw [P.countableLub]
    exact forall_congr' fun i => by rw [P.mk_rep]; exact (P.order_rep _ _).symm

end PreAlgebra
end CK
