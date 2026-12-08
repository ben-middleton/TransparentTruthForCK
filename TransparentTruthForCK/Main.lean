import TransparentTruthForCK.TwistRepresentation
import TransparentTruthForCK.CountableWorlds
import TransparentTruthForCK.Theory

namespace CK

/-- A model on the standard natural numbers whose worlds embed in `Nat`.
Sentence codes have their sentences' extensions, noncodes have empty extension,
and each existential true at the root has a numeral witness there.
`StandardTruthModel.uniform` derives uniform disquotation from these data. -/
structure StandardTruthModel where
  Worlds : Type
  model : Model Nat Worlds
  countable : ∃ code : Worlds → Nat, ∀ x y, code x = code y → x = y
  standard : StandardArithmetic model
  transparent : Transparent model
  witnesses : RootWitnesses model
  noncode : ∀ k, (¬ ∃ A : Sentence, Coding.code A = k) → model.tr k = empty

/-- A nontrivial positive algebra with solvable equations, distributive countable
bounds and a countably join-prime unit yields a standard truth model. The proof
represents its orthogonal twist on prime filters and restricts to countably many worlds. -/
theorem standardTruthModel_of_positiveAlgebra (B : PositiveAlgebra L)
    (nontrivial : B.one ≠ B.zero) (solve : B.Solvable)
    (bounds : DistributiveBounds B.toValueOps B.le)
    (prime : ∀ f, B.supremum f = B.one → ∃ k, f k = B.one) :
    Nonempty StandardTruthModel := by
  obtain ⟨M,S,tr,wit,nc⟩ := B.standard_model nontrivial solve bounds prime (fun _ _ => B.twist.zero)
  refine ⟨⟨CountableWorlds.World M,CountableWorlds.model M S,CountableWorlds.countable M,
    CountableWorlds.standard M S,CountableWorlds.transparent M S tr,
    CountableWorlds.witnesses M S wit,?_⟩⟩
  intro k h; apply region_ext; intro w
  change M.tr k w.val ↔ False
  rw [nc k h]; rfl

namespace StandardTruthModel
variable (T : StandardTruthModel)
include T
theorem uniform (A : Formula n) : T.model.value (uniformDisquotation A) emptyEnv T.model.frame.g :=
  uniformDisquotation_valid T.standard T.transparent A

theorem omitted_universal (A : Formula 1) (h : ¬ T.model.value (.all A) emptyEnv T.model.frame.g) :
    ∃ k, ¬ T.model.value (A.inst (Term.numeral k)) emptyEnv T.model.frame.g := by
  classical
  simpa only [T.standard.root_all_numerals,Classical.not_forall] using h

theorem arithmetic_exact {A : Sentence} (h : A.IsArithmetic) :
    Entails WithUniformTA A ↔ A.natHolds emptyEnv :=
  arithmetic_consequences T.standard T.transparent h

theorem omega_consistency (A : Formula 1) :
    Entails WithUniformTA (.ex A) → ¬ ∀ k, Entails WithUniformTA (A.inst (Term.numeral k)).neg :=
  omega_consistent T.witnesses (WithUniformTA_valid T.standard T.transparent) A
end StandardTruthModel
end CK
