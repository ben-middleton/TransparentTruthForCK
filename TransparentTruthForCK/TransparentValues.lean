import TransparentTruthForCK.StandardModel

namespace CK

/-- Algebraic sentence values for the full language, including numerical
instances of quantifiers and truth atoms at codes of arbitrary sentences. -/
structure TransparentValues where
  Carrier : Type
  algebra : PositiveAlgebra Carrier
  frameLaws : algebra.FrameHypotheses
  bounds : DistributiveBounds algebra.toValueOps algebra.le
  prime : ∀ f, algebra.supremum f = algebra.one → ∃ k, f k = algebra.one
  table : Address → Carrier
  equations : algebra.toValueOps.Solves (fun _ _ => algebra.zero) table
  instanceValue : ∀ (A : Formula (n+1)) k (ρ : Env Nat n),
    table (address (A.inst (Term.numeral k)) ρ) = table (address A (extend k ρ))
  arithmetic : ∀ (A : Formula n) (ρ : Env Nat n), A.IsArithmetic →
    (A.natHolds ρ → table (address A ρ) = algebra.one) ∧
    (¬ A.natHolds ρ → table (address A ρ) = algebra.zero)

namespace TransparentValues
variable (T : TransparentValues)
def value (A : Sentence) := T.table (address A emptyEnv)
theorem truth (A : Sentence) : T.value (.truth (quote A)) = T.value A := by
  rw [value,T.equations]
  change lookup _ _ ((Term.numeral (Coding.code A)).eval standardArithmetic emptyEnv) = _
  rw [Term.eval_numeral,lookup_code]
  rfl
theorem noncode (k : Nat) (h : ¬ ∃ A : Sentence, Coding.code A = k) :
    T.value (.truth (Term.numeral k)) = T.algebra.zero := by
  rw [value,T.equations]
  change lookup _ _ ((Term.numeral k).eval standardArithmetic emptyEnv) = _
  rw [Term.eval_numeral,lookup_noncode _ _ _ h]
theorem all (A : Formula 1) :
    T.value (.all A) = T.algebra.infimum (fun k => T.value (A.inst (Term.numeral k))) := by
  rw [value,T.equations]
  exact congrArg T.algebra.infimum (funext fun k => (T.instanceValue A k emptyEnv).symm)
theorem ex (A : Formula 1) :
    T.value (.ex A) = T.algebra.supremum (fun k => T.value (A.inst (Term.numeral k))) := by
  rw [value,T.equations]
  exact congrArg T.algebra.supremum (funext fun k => (T.instanceValue A k emptyEnv).symm)
end TransparentValues

/-- The response-family algebra, with simultaneous solutions for positive
equations of individually finite depth. -/
structure ResponseAlgebra where
  Carrier : Type
  algebra : PositiveAlgebra Carrier
  nontrivial : algebra.one ≠ algebra.zero
  bounds : DistributiveBounds algebra.toValueOps algebra.le
  prime : ∀ f, algebra.supremum f = algebra.one → ∃ k, f k = algebra.one
  solve : ∀ (I : Type) (d : I → Nat) (sys : I → (I → Carrier) → Carrier),
    (∀ i, PositiveAlgebra.Expression algebra I (d i) (sys i)) → ∃ s, ∀ i, s i = sys i s

open Coefficients ResponseDomain in
theorem response_algebra : Nonempty ResponseAlgebra := by
  let H := (Table.presentation Dyadic.scalars numberIndices).algebra
  let J := Table.moveInf Dyadic.scalars numberIndices moveIndices
  let B := familyAlgebra H J
  have nz := Table.separated Dyadic.scalars numberIndices Dyadic.nontrivial
  exact ⟨⟨_,B,FamilyValue.nontrivial H J nz,FamilyValue.bounds H J,FamilyValue.prime H J nz,
    fun _ => family_solvable_at_depths H J (Table.solvable_at_depths _ _ _ Dyadic.scalar_solvable)⟩⟩

open Coefficients ResponseDomain in
theorem transparent_sentence_values : Nonempty TransparentValues := by
  obtain ⟨P⟩ := response_algebra
  let B := P.algebra
  have nontrivial := P.nontrivial
  have bp := P.prime
  let K := B.twistAlgebra
  have bounds := B.twist_bounds P.bounds
  have prime := B.prime_unit bp
  have laws : K.FrameHypotheses :=
    ⟨fun eq => nontrivial (congrArg (fun p : B.Pair => p.val.1) eq),
      K.binary_prime prime,
      fun a => by change B.twistAlgebra.neg (B.twistAlgebra.neg a) = a; rw [B.twist_neg,B.twist_neg]; rfl,
      K.binary_distrib bounds⟩
  let base : Nat → List Nat → B.Pair := fun _ _ => K.zero
  obtain ⟨table,sol⟩ := B.sentence_solution base
    (fun I d => P.solve I (fun _ => d))
  let F := ResiduatedLattice.PrimeFilter.representation laws
  let R := F.toRepresentation bounds
  let M := R.model base table sol
  have ar := R.standard base table sol
  have same (x y : B.Pair) (h : R.ext x = R.ext y) : x = y := by
    apply K.antisymm
    · apply (F.order _ _).mp
      change Sub (R.ext x) (R.ext y)
      rw [h]; exact fun _ => id
    · apply (F.order _ _).mp
      change Sub (R.ext y) (R.ext x)
      rw [h]; exact fun _ => id
  have truth {n : Nat} (a : Formula n) (ρ : Env Nat n) : M.value a ρ = R.ext (table (address a ρ)) :=
    R.truth_lemma base table sol a ρ
  refine ⟨⟨_,K,laws,bounds,prime,table,sol,?_,?_⟩⟩
  · intro n a k ρ
    apply same
    rw [← truth,← truth]
    exact ar.value_numeral_instance a k ρ
  · intro n a ρ arithmetic
    have ext := (truth a ρ).symm.trans (ar.value_arithmetic arithmetic ρ)
    constructor
    · intro yes; apply same; rw [ext,R.one]; exact region_ext (fun _ => iff_true_intro yes)
    · intro no; apply same; rw [ext,R.zero]; exact region_ext (fun _ => iff_false_intro no)

end CK
