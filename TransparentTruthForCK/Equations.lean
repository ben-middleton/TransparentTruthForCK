import TransparentTruthForCK.Twist

namespace CK
namespace PositiveAlgebra

inductive BinaryOp where | meet | join | tensor | arrow

def BinaryOp.apply (op : BinaryOp) (B : PositiveAlgebra L) : L → L → L :=
  match op with
  | .meet => B.meet
  | .join => B.join
  | .tensor => B.tensor
  | .arrow => B.arrow

/-- Uniform finite depth is explicit even at a countably branching node. -/
inductive Expression (B : PositiveAlgebra L) (I : Type) : Nat → ((I → L) → L) → Prop where
  | lit (a : L) : Expression B I d (fun _ => a)
  | read (i : I) : Expression B I d (fun s => s i)
  | bin (op : BinaryOp) : Expression B I d f → Expression B I d g →
      Expression B I (d+1) (fun s => op.apply B (f s) (g s))
  | inf (f : Nat → (I → L) → L) : (∀ k, Expression B I d (f k)) →
      Expression B I (d+1) (fun s => B.infimum (fun k => f k s))
  | sup (f : Nat → (I → L) → L) : (∀ k, Expression B I d (f k)) →
      Expression B I (d+1) (fun s => B.supremum (fun k => f k s))

/-- The simultaneous-equation property used from the coefficient/family construction. -/
def Solvable (B : PositiveAlgebra L) :=
  ∀ (I : Type) (d : Nat) (sys : I → (I → L) → L),
    (∀ i, Expression B I d (sys i)) → ∃ s : I → L, ∀ i, s i = sys i s

variable (B : PositiveAlgebra L) (base : Nat → List Nat → B.Pair)

private def rows (s : Address × Bool → L) (a : Address) : L × L :=
  (s (a,false),s (a,true))

private noncomputable def proposed (a : Address) (s : Address × Bool → L) :=
  B.pairOps.body (fun p ts => (base p ts).val) (rows s) a

private theorem proposed_expression (a : Address) (d : Nat) :
    Expression B _ (d+2) (fun s => (proposed B base a s).1) ∧
    Expression B _ (d+2) (fun s => (proposed B base a s).2) := by
  classical
  obtain ⟨n,A,ρ⟩ := a
  unfold proposed
  cases A with
  | atom p ts =>
    let v := base p (ts.map (Term.eval standardArithmetic ρ))
    exact ⟨.lit v.val.1,.lit v.val.2⟩
  | bot => exact ⟨.lit B.zero,.lit B.one⟩
  | top => exact ⟨.lit B.one,.lit B.zero⟩
  | equal t u =>
    simp only [ValueOps.body]
    split <;> exact ⟨.lit _,.lit _⟩
  | truth t =>
    simp only [ValueOps.body, lookup]
    split
    · exact ⟨.read _,.read _⟩
    · exact ⟨.lit _,.lit _⟩
  | conj => exact ⟨.bin .meet (.read _) (.read _),.bin .join (.read _) (.read _)⟩
  | disj => exact ⟨.bin .join (.read _) (.read _),.bin .meet (.read _) (.read _)⟩
  | impl => exact ⟨.bin .meet (.bin .arrow (.read _) (.read _)) (.bin .arrow (.read _) (.read _)),
      .bin .tensor (.read _) (.read _)⟩
  | all => exact ⟨.inf _ (fun _ => .read _),.sup _ (fun _ => .read _)⟩
  | ex => exact ⟨.sup _ (fun _ => .read _),.inf _ (fun _ => .read _)⟩

/-- The extra meet enforces orthogonality before the original equations are recovered. -/
private noncomputable def system (i : Address × Bool) (s : Address × Bool → L) : L :=
  match i.2 with
  | false => (proposed B base i.1 s).1
  | true => B.meet (proposed B base i.1 s).2 (B.arrow (s (i.1,false)) B.zero)

private theorem system_expression (i : Address × Bool) : Expression B _ 3 (system B base i) := by
  obtain ⟨a,pos | neg⟩ := i
  · exact (proposed_expression B base a 1).1
  · exact .bin .meet (proposed_expression B base a 0).2 (.bin .arrow (.read _) (.lit _))

private theorem body_val (f : Address → B.Pair) (a : Address) :
    (B.twist.body base f a).val =
      B.pairOps.body (fun p ts => (base p ts).val) (fun i => (f i).val) a := by
  classical
  obtain ⟨n,A,ρ⟩ := a
  cases A <;> try rfl
  · simp only [ValueOps.body]; split <;> rfl
  · simp only [ValueOps.body,lookup]; split <;> rfl

/-- A solution of a finite-depth positive system yields all the orthogonal sentence
values simultaneously, including references in conditional antecedents and quantifiers. -/
theorem sentence_solution (solve : B.Solvable) : ∃ f, B.twist.Solves base f := by
  obtain ⟨s,hs⟩ := solve _ 3 (system B base) (system_expression B base)
  have good (a : Address) : B.Orth (rows s a) := by
    apply B.resid.mpr
    change B.le (s (a,true)) _
    rw [hs (a,true)]
    exact (B.glb.mp (B.refl _)).2
  let f : Address → B.Pair := fun a => ⟨rows s a,good a⟩
  refine ⟨f,fun a => Subtype.ext ?_⟩
  have val : (B.twist.body base f a).val = proposed B base a s := body_val B base f a
  rw [val]
  have xpos : s (a,false) = (proposed B base a s).1 := hs (a,false)
  apply Prod.ext xpos
  change s (a,true) = (proposed B base a s).2
  rw [hs (a,true)]
  apply B.antisymm (B.glb.mp (B.refl _)).1
  apply B.glb.mpr
  refine ⟨B.refl _, B.resid.mp ?_⟩
  rw [xpos, ← val]
  exact (B.twist.body base f a).property

/-- Assembly of the represented standard model. The two substantial inputs are an
equation-solving positive algebra with prime unit and a representation of its twist. -/
theorem standard_model_of_representation (base : Nat → List Nat → B.Pair) (solve : B.Solvable)
    (prime : ∀ f, B.supremum f = B.one → ∃ k, f k = B.one)
    (R : Representation B.twist W) :
    ∃ M : Model Nat W, StandardArithmetic M ∧ Transparent M ∧ RootWitnesses M ∧
      ∀ k, (¬ ∃ A : Sentence, Coding.code A = k) → M.tr k = empty := by
  obtain ⟨f,h⟩ := B.sentence_solution base solve
  exact ⟨R.model base f h,R.standard base f h,R.transparent base f h,
    R.witnesses base f h (B.prime_unit prime),R.noncode base f h⟩

end PositiveAlgebra
end CK
