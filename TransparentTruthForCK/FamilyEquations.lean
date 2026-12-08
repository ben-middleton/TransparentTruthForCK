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
      intro u; classical
      by_cases hit : ∃ i, u.has (.header i)
      · obtain ⟨i,hi⟩ := hit
        simp only [rawJoin,sup_at B hi,either]
        by_cases z : i = 0
        · simp only [z,if_pos rfl]; exact .pad (.pad (hf _))
        · simp only [if_neg z]; exact .pad (.pad (hg _))
      · simp only [rawJoin,sup_at_missing B hit]; exact .lit _
  | inf fs _ ih =>
    let rows i := (ih i).choose
    refine ⟨fun s => rawInf B (fun i => rows i s),fun u => .pad (.inf _ (fun i => (ih i).choose_spec.1 _)),?_⟩
    intro s; rw [← FamilyValue.infimum B J]
    exact congrArg (familyAlgebra B J).infimum (funext fun i => (ih i).choose_spec.2 s)
  | sup fs _ ih =>
    let rows i := (ih i).choose
    refine ⟨fun s => rawSup B (fun i => rows i s),?_,?_⟩
    · intro u; classical
      by_cases hit : ∃ i, u.has (.header i)
      · obtain ⟨i,hi⟩ := hit
        simp only [sup_at B hi]; exact .pad (.pad ((ih i).choose_spec.1 _))
      · simp only [sup_at_missing B hit]; exact .lit _
    · intro s; rw [← FamilyValue.supremum B J]
      exact congrArg (familyAlgebra B J).supremum (funext fun i => (ih i).choose_spec.2 s)

/-- Each equation may have its own finite depth. At a fixed response input its
coefficient equation is independent of every other equation's depth. -/
theorem family_solvable_at_depths (B : PositiveAlgebra H) (J : MoveInf B)
    (solve : ∀ (A : Type) (depths : A → Nat) (sys : A → (A → H) → H),
      (∀ i, CoefficientExpression B J A (depths i) (sys i)) → ∃ s, ∀ i, s i = sys i s)
    {I : Type} (depths : I → Nat) (sys : I → (I → FamilyValue B) → FamilyValue B)
    (formed : ∀ i, PositiveAlgebra.Expression (familyAlgebra B J) I (depths i) (sys i)) :
    ∃ s, ∀ i, s i = sys i s := by
  let h i := lift_expression (formed i)
  let expanded (c : I × Move) (s : I × Move → H) := (h c.1).choose s c.2
  obtain ⟨s,sol⟩ := solve _ (fun c => depth (depths c.1)) expanded (fun c => (h c.1).choose_spec.1 c.2)
  refine ⟨assignment B s,fun i => ?_⟩
  have row : (fun u => s (i,u)) = (h i).choose s := funext fun u => sol (i,u)
  exact (congrArg (ofFamily B) row).trans ((h i).choose_spec.2 s)

/-- A single coefficient system solves all coordinates of all family equations.
Every coefficient address is fixed independently of the assignment being solved. -/
theorem family_solvable (B : PositiveAlgebra H) (J : MoveInf B) (solve : CoefficientSolvable B J) :
    (familyAlgebra B J).Solvable := by
  intro I d sys formed
  let h i := lift_expression (formed i)
  let expanded (c : I × Move) (s : I × Move → H) := (h c.1).choose s c.2
  obtain ⟨s,sol⟩ := solve _ (depth d) expanded (fun c => (h c.1).choose_spec.1 c.2)
  refine ⟨assignment B s,fun i => ?_⟩
  have row : (fun u => s (i,u)) = (h i).choose s := funext fun u => sol (i,u)
  exact (congrArg (ofFamily B) row).trans ((h i).choose_spec.2 s)

/-- A nontrivial coefficient algebra with meets indexed by moves and solutions
to coefficient equations yields a standard truth model via its algebra of response families. -/
theorem standardTruthModel_of_coefficients (B : PositiveAlgebra H) (J : MoveInf B)
    (nontrivial : B.one ≠ B.zero) (solve : CoefficientSolvable B J) : Nonempty StandardTruthModel :=
  standardTruthModel_of_positiveAlgebra (familyAlgebra B J) (FamilyValue.nontrivial B J nontrivial)
    (family_solvable B J solve) (FamilyValue.bounds B J) (FamilyValue.prime B J nontrivial)

end CK.ResponseDomain
