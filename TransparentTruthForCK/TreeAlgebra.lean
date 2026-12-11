import TransparentTruthForCK.AffineTrees
import TransparentTruthForCK.CoefficientSignature

namespace CK.Coefficients.Tree
open Bag
variable {K : Type} {a b c d : Tree K}

/-- Comparison is a sequent with the source dualized. -/
def le (a b : Tree K) := Provable (single b + single (dual a))
theorem refl (a : Tree K) : le a a := Provable.ident _
theorem trans (h : le a b) (k : le b c) : le a c :=
  (Provable.cut h (k.rearrange (swap ..))).rearrange (swap ..)

theorem greatest (a : Tree K) : le a unit := Provable.unit _
theorem least (a : Tree K) : le (dual unit) a := by
  unfold le; rw [dual_dual,swap]; exact Provable.unit _

theorem separated : ¬ le (unit : Tree K) (dual unit) := by
  intro h
  have u : Provable (single (unit : Tree K) + 0) := Provable.unit _
  have d : Provable (single (dual (unit : Tree K))) := by simpa using u.cut h
  exact Provable.consistent (K := K) (u.cut (Δ := 0) d)

theorem dual_le : le (dual a) b ↔ le (dual b) a := by
  simp only [le,dual_dual,swap (single a)]

theorem tensor_le : le (tensor a b) c ↔ Provable (single (dual a) + (single (dual b) + single c)) := by
  rw [le,swap,Provable.par]

theorem mono (h : le a b) (k : le c d) : le (tensor a c) (tensor b d) :=
  tensor_le.mpr ((Provable.tensor h k).rearrange (by ac_rfl))

theorem comm (a b : Tree K) : le (tensor a b) (tensor b a) :=
  tensor_le.mpr ((tensor_le.mp (refl (tensor b a))).rearrange (by ac_rfl))

theorem tensor_unit (a : Tree K) : le (tensor unit a) a ∧ le a (tensor unit a) := by
  constructor
  · apply tensor_le.mpr
    obtain ⟨p,h⟩ := Provable.ident a
    exact ⟨p, (h.add 0 (single (dual unit))).rearrange (by ac_rfl)⟩
  · have u : Provable (single (unit : Tree K) + 0) := Provable.unit _
    simpa only [le,zero_add] using u.tensor (Provable.ident a)

theorem tensor_assoc (a b c : Tree K) : le (tensor (tensor a b) c) (tensor a (tensor b c)) ∧
    le (tensor a (tensor b c)) (tensor (tensor a b) c) := by
  have eq (x : Tree K) : le (tensor (tensor a b) c) x ↔ le (tensor a (tensor b c)) x := by
    rw [tensor_le,Provable.par,tensor_le]
    conv => rhs; rw [swap,assoc,Provable.par]
    constructor <;> intro h <;> exact h.rearrange (by ac_rfl)
  exact ⟨(eq _).mpr (refl _),(eq _).mp (refl _)⟩

def arrow (a b : Tree K) := dual (tensor a (dual b))

theorem resid : le (tensor a b) c ↔ le b (arrow a c) := by
  rw [tensor_le,arrow,le,Provable.par,dual_dual,swap (single c)]

/-- Fill the unused summands with zero so one K-ary constructor handles
all smaller arities, including the empty join. -/
noncomputable def extend (E : Indices I K) (f : I → Tree K) (k : K) : Tree K := by
  classical
  exact if h : ∃ i, E.key i = k then f h.choose else dual unit

noncomputable def sup (E : Indices I K) (f : I → Tree K) := sum (extend E f)
noncomputable def inf (E : Indices I K) (f : I → Tree K) := dual (sup E (fun i => dual (f i)))

theorem sup_lub (E : Indices I K) (f : I → Tree K) (x : Tree K) :
    le (sup E f) x ↔ ∀ i, le (f i) x := by
  classical
  constructor
  · intro h i
    have ex : ∃ j, E.key j = E.key i := ⟨i,rfl⟩
    have hit : extend E f (E.key i) = f i := by simp only [extend,dif_pos ex,E.injective ex.choose_spec]
    rw [← hit]; exact trans (Provable.inject (extend E f) (E.key i)) h
  · intro h
    rw [le,swap]; apply Provable.all
    intro k; rw [swap]
    unfold extend; split
    · apply h
    · exact least _

theorem inf_glb (E : Indices I K) (f : I → Tree K) (x : Tree K) :
    le x (inf E f) ↔ ∀ i, le x (f i) := by
  have eq (a b : Tree K) : le a (dual b) ↔ le b (dual a) := by rw [le,le,swap]
  rw [inf,eq,sup_lub]
  simp only [le,dual_dual,swap (single (dual x))]

def two (a b : Tree K) (i : Nat) := if i = 0 then a else b

noncomputable def presentation (N : Indices Nat K) : PreAlgebra (Tree K) where
  zero := dual unit
  one := unit
  tensor := tensor
  arrow := arrow
  meet a b := inf N (two a b)
  join a b := sup N (two a b)
  infimum := inf N
  supremum := sup N
  le := le
  refl := refl
  trans := trans
  least := least
  greatest := greatest
  comm := comm
  unit := tensor_unit
  assoc := tensor_assoc
  mono := mono
  resid := resid
  glb := by
    intro a b c; rw [inf_glb]
    exact ⟨fun h => ⟨h 0,h 1⟩,fun ⟨ha,hb⟩ i => by cases i <;> assumption⟩
  lub := by
    intro a b c; rw [sup_lub]
    exact ⟨fun h => ⟨h 0,h 1⟩,fun ⟨ha,hb⟩ i => by cases i <;> assumption⟩
  countableGlb := inf_glb N _ _
  countableLub := sup_lub N _ _

variable (N : Indices Nat K)

noncomputable def indexed : IndexedAlgebra K (presentation N).Carrier :=
  .ofPreAlgebra (presentation N) inf sup inf_glb sup_lub

theorem nontrivial : (indexed N).base.one ≠ (indexed N).base.zero :=
  fun h => separated (((presentation N).mk_eq.mp h).1)

theorem neg_embed (a : Tree K) :
    (indexed N).base.neg ((presentation N).embed a) = (presentation N).embed (dual a) := by
  let P := presentation N
  change P.binary P.arrow (P.embed a) (P.embed P.zero) = _
  rw [P.binary_arrow]
  apply P.mk_eq.mpr
  change le (arrow a (dual unit)) (dual a) ∧ le (dual a) (arrow a (dual unit))
  have rev {x y : Tree K} (h : le x y) : le (dual y) (dual x) := by
    rw [dual_le,dual_dual]; exact h
  rw [arrow,dual_dual]
  exact ⟨rev (trans (tensor_unit a).2 (comm ..)),rev (trans (comm ..) (tensor_unit a).1)⟩

theorem involutive : ∀ x, (indexed N).base.neg ((indexed N).base.neg x) = x := by
  intro x
  rw [← (presentation N).mk_rep x,neg_embed,neg_embed,dual_dual]

end CK.Coefficients.Tree
