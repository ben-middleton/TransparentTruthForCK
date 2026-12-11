import TransparentTruthForCK.CoefficientSignature
import TransparentTruthForCK.FamilyAlgebra
import TransparentTruthForCK.Main

namespace CK.ResponseDomain

/-- In a coefficient row a family residual uses one meet indexed by all moves. -/
inductive CoefficientExpression (B : PositiveAlgebra H) (J : MoveInf B) (I : Type) :
    Nat → ((I → H) → H) → Prop where
  | lit (x : H) : CoefficientExpression B J I d (fun _ => x)
  | read (i : I) : CoefficientExpression B J I d (fun s => s i)
  | pad : CoefficientExpression B J I d f → CoefficientExpression B J I (d+1) f
  | bin (op : PositiveAlgebra.BinaryOp) : CoefficientExpression B J I d f → CoefficientExpression B J I d g →
      CoefficientExpression B J I (d+1) (fun s => op.apply B (f s) (g s))
  | inf (fs : Nat → (I → H) → H) : (∀ i, CoefficientExpression B J I d (fs i)) →
      CoefficientExpression B J I (d+1) (fun s => B.infimum (fun i => fs i s))
  | wide (fs : Move → (I → H) → H) : (∀ i, CoefficientExpression B J I d (fs i)) →
      CoefficientExpression B J I (d+1) (fun s => J.op (fun i => fs i s))

def CoefficientSolvable (B : PositiveAlgebra H) (J : MoveInf B) :=
  ∀ (I : Type) (d : Nat) (sys : I → (I → H) → H),
    (∀ i, CoefficientExpression B J I d (sys i)) → ∃ s, ∀ i, s i = sys i s

private def depth : Nat → Nat | 0 => 0 | d+1 => depth d + 2
private def assignment (B : PositiveAlgebra H) (s : I × Move → H) (i : I) : FamilyValue B :=
  ofFamily B (fun u => s (i,u))

private def Lifts (B : PositiveAlgebra H) (J : MoveInf B) (d : Nat) (f : (I → FamilyValue B) → FamilyValue B) :=
  ∃ row : (I × Move → H) → Family H,
    (∀ u, CoefficientExpression B J _ (depth d) (fun s => row s u)) ∧
    ∀ s, ofFamily B (row s) = f (assignment B s)

private theorem lift_expression {B : PositiveAlgebra H} {J : MoveInf B} {I : Type}
    {f : (I → FamilyValue B) → FamilyValue B} {d : Nat}
    (h : PositiveAlgebra.Expression (familyAlgebra B J) I d f) : Lifts B J d f := by
  induction h with
  | lit x => exact ⟨fun _ => representative B x,fun _ => .lit _,fun _ => of_representative B x⟩
  | read i => exact ⟨fun s u => s (i,u),fun u => .read (i,u),fun _ => rfl⟩
  | bin op _ _ ih ik =>
    obtain ⟨f,hf,vf⟩ := ih
    obtain ⟨g,hg,vg⟩ := ik
    cases op with
    | meet =>
      exact ⟨fun s => rawMeet B (f s) (g s),fun u => .pad (.bin .meet (hf _) (hg _)),
        fun s => by rw [← FamilyValue.meet B J,vf,vg]; rfl⟩
    | tensor =>
      exact ⟨fun s => rawTensor B (f s) (g s),fun u => .pad (.bin .tensor (hf _) (hg _)),
        fun s => by rw [← FamilyValue.tensor B J,vf,vg]; rfl⟩
    | arrow =>
      exact ⟨fun s => rawArrow B J (f s) (g s),fun e => .wide _ (fun v => .bin .arrow (hf v) (hg (app e v))),
        fun s => by rw [← FamilyValue.arrow B J,vf,vg]; rfl⟩
    | join =>
      refine ⟨fun s => rawJoin B (f s) (g s),?_,fun s => by rw [← FamilyValue.join B J,vf,vg]; rfl⟩
      intro u
      simp only [rawJoin,rawSup,TaggedInputs.taggedJoin]
      split
      · exact .lit _
      · simp only [either]; split
        · exact .pad (.pad (hf _))
        · exact .pad (.pad (hg _))
  | inf fs _ ih =>
    let rows i := (ih i).choose
    refine ⟨fun s => rawInf B (fun i => rows i s),fun u => .pad (.inf _ (fun i => (ih i).choose_spec.1 _)),?_⟩
    intro s; rw [← FamilyValue.infimum B J]
    exact congrArg (familyAlgebra B J).infimum (funext fun i => (ih i).choose_spec.2 s)
  | sup fs _ ih =>
    let rows i := (ih i).choose
    refine ⟨fun s => rawSup B (fun i => rows i s),?_,?_⟩
    · intro u
      simp only [rawSup,TaggedInputs.taggedJoin]
      split
      · exact .lit _
      · exact .pad (.pad ((ih _).choose_spec.1 _))
    · intro s; rw [← FamilyValue.supremum B J]
      exact congrArg (familyAlgebra B J).supremum (funext fun i => (ih i).choose_spec.2 s)

/-- Solve one equation per pair (unknown, input). The response input is
fixed before solving, including in the residual's meet over all moves. -/
private theorem solve_rows (B : PositiveAlgebra H) (J : MoveInf B) {I : Type}
    (d : I → Nat) (sys : I → (I → FamilyValue B) → FamilyValue B)
    (formed : ∀ i, PositiveAlgebra.Expression (familyAlgebra B J) I (d i) (sys i))
    (solve : ∀ f : I × Move → (I × Move → H) → H,
      (∀ c, CoefficientExpression B J _ (depth (d c.1)) (f c)) → ∃ s, ∀ i, s i = f i s) :
    ∃ s, ∀ i, s i = sys i s := by
  let h i := lift_expression (formed i)
  obtain ⟨s,sol⟩ := solve (fun c t => (h c.1).choose t c.2) (fun c => (h c.1).choose_spec.1 c.2)
  refine ⟨assignment B s,fun i => ?_⟩
  have row : (fun u => s (i,u)) = (h i).choose s := funext fun u => sol (i,u)
  exact (congrArg (ofFamily B) row).trans ((h i).choose_spec.2 s)

theorem family_solvable_at_depths (B : PositiveAlgebra H) (J : MoveInf B)
    (solve : ∀ (A : Type) (depths : A → Nat) (sys : A → (A → H) → H),
      (∀ i, CoefficientExpression B J A (depths i) (sys i)) → ∃ s, ∀ i, s i = sys i s)
    {I : Type} (depths : I → Nat) (sys : I → (I → FamilyValue B) → FamilyValue B)
    (formed : ∀ i, PositiveAlgebra.Expression (familyAlgebra B J) I (depths i) (sys i)) :
    ∃ s, ∀ i, s i = sys i s :=
  solve_rows B J depths sys formed (solve (I × Move) (fun c => depth (depths c.1)))

theorem family_solvable (B : PositiveAlgebra H) (J : MoveInf B) (solve : CoefficientSolvable B J) :
    (familyAlgebra B J).Solvable :=
  fun _ d sys formed => solve_rows B J (fun _ => d) sys formed (solve _ (depth d))

/-- A nontrivial coefficient algebra with meets indexed by moves and solutions
to coefficient equations yields a standard truth model via its algebra of response families. -/
theorem standardTruthModel_of_coefficients (B : PositiveAlgebra H) (J : MoveInf B)
    (nontrivial : B.one ≠ B.zero) (solve : CoefficientSolvable B J) : Nonempty StandardTruthModel :=
  standardTruthModel_of_positiveAlgebra (familyAlgebra B J) (FamilyValue.nontrivial B J nontrivial)
    (family_solvable B J solve) (FamilyValue.bounds B J) (FamilyValue.prime B J nontrivial)

end CK.ResponseDomain

namespace CK.Coefficients

abbrev Label := Sum Nat ResponseDomain.Move

def numberIndices : Indices Nat Label := ⟨Sum.inl,fun eq => Sum.inl.inj eq⟩
def moveIndices : Indices ResponseDomain.Move Label := ⟨Sum.inr,fun eq => Sum.inr.inj eq⟩

def IndexedAlgebra.moveInf (B : IndexedAlgebra K H) (E : Indices ResponseDomain.Move K) :
    ResponseDomain.MoveInf B.base := ⟨B.inf E,B.glb E _ _⟩

theorem IndexedAlgebra.expression (B : IndexedAlgebra K H) (N : Indices Nat K)
    (E : Indices ResponseDomain.Move K)
    (h : ResponseDomain.CoefficientExpression B.base (B.moveInf E) I d f) : B.Expression I f := by
  induction h with
  | lit => exact .lit _
  | read => exact .read _
  | bin op _ _ l r => exact .bin op l r
  | pad _ ih => exact ih
  | wide _ _ ih => exact .inf E _ ih
  | inf fs _ ih =>
    have eq : B.base.infimum = B.inf N := by
      funext g
      exact B.base.antisymm ((B.glb N ..).mpr (B.base.countableGlb.mp (B.base.refl _)))
        (B.base.countableGlb.mpr ((B.glb N ..).mp (B.base.refl _)))
    rw [eq]; exact .inf N fs ih

end CK.Coefficients
