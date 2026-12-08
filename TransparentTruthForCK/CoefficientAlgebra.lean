import TransparentTruthForCK.TableBounds
import TransparentTruthForCK.AlgebraQuotient
import TransparentTruthForCK.FamilyEquations

namespace CK.Coefficients
namespace Table
variable (V : Scalars S)

noncomputable def presentation (N : Indices Nat K) : PreAlgebra (Table K S) where
  zero := fun _ _ => V.zero
  one := fun _ _ => V.one
  tensor := tensor V
  arrow := arrow V
  meet a b := inf V N (ResponseDomain.either a b)
  join a b := sup V N (ResponseDomain.either a b)
  infimum := inf V N
  supremum := sup V N
  le := Below V
  refl := refl V
  trans := trans V
  least := fun a => ⟨⟨_,_,Move.second_mono,Move.first_mono,fun _ _ => V.least _⟩⟩
  greatest := fun a => ⟨⟨_,_,Move.second_mono,Move.first_mono,fun _ _ => V.greatest _⟩⟩
  comm := tensor_swap V
  unit := unit V
  assoc := tensor_assoc V
  mono := tensor_mono V
  resid := resid V _ _ _
  glb := by
    intro a b c; rw [inf_glb]
    exact ⟨fun h => ⟨h 0,h 1⟩,fun ⟨ha,hb⟩ i => by cases i <;> assumption⟩
  lub := by
    intro a b c; rw [sup_lub]
    exact ⟨fun h => ⟨h 0,h 1⟩,fun ⟨ha,hb⟩ i => by cases i <;> assumption⟩
  countableGlb := inf_glb V N _ _
  countableLub := sup_lub V N _ _

theorem separated (N : Indices Nat K) (nz : ¬ V.le V.one V.zero) :
    (presentation V N).algebra.one ≠ (presentation V N).algebra.zero := by
  intro h
  obtain ⟨cmp⟩ := ((presentation V N).mk_eq.mp h).1
  exact nz (cmp.valid Move.empty Move.empty)

variable (N : Indices Nat K) (E : Indices ResponseDomain.Move K)

noncomputable def moveInf : ResponseDomain.MoveInf (presentation V N).algebra where
  op := (presentation V N).many (inf V E)
  glb := by
    intro a f
    let P := presentation V N
    change P.order a (P.embed (inf V E (fun i => P.rep (f i)))) ↔ ∀ i, P.order a (f i)
    rw [← P.mk_rep a]
    change Below V (P.rep a) (inf V E _) ↔ _
    rw [inf_glb]; exact forall_congr' fun i => by rw [P.mk_rep]; exact (P.order_rep _ _).symm

theorem moveInf_mk (f : ResponseDomain.Move → Table K S) :
    (moveInf V N E).op (fun i => (presentation V N).embed (f i)) =
    (presentation V N).embed (inf V E f) := by
  apply (presentation V N).many_mk
  intro p q pq
  exact (inf_glb V E q _).mpr fun i => trans V (projection_inf V E p i) (pq i)

end Table

abbrev Label := Sum Nat ResponseDomain.Move

def numberIndices : Indices Nat Label := ⟨Sum.inl,fun eq => Sum.inl.inj eq⟩
def moveIndices : Indices ResponseDomain.Move Label := ⟨Sum.inr,fun eq => Sum.inr.inj eq⟩

end CK.Coefficients
