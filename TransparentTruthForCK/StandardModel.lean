import TransparentTruthForCK.TransparentValues

namespace CK
/-- Standard transparent truth for the full language, with countably many worlds
and a numeral witness at the least world for every existential true there. -/
theorem standardTruthModel : Nonempty StandardTruthModel := by
  obtain ⟨P⟩ := response_algebra
  exact standardTruthModel_of_positiveAlgebra P.algebra P.nontrivial P.solvable P.bounds P.prime

theorem arithmetic_exact {A : Sentence} (h : A.IsArithmetic) :
    Entails WithUniformTA A ↔ A.natHolds emptyEnv :=
  (Classical.choice standardTruthModel).arithmetic_exact h

theorem omega_consistency (A : Formula 1) :
    Entails WithUniformTA (.ex A) → ¬ ∀ k, Entails WithUniformTA (A.inst (Term.numeral k)).neg :=
  (Classical.choice standardTruthModel).omega_consistency A

theorem omega_consistency_all (A : Formula 1) :
    (∀ k, Entails WithUniformTA (A.inst (Term.numeral k))) → ¬ Entails WithUniformTA (Formula.all A).neg := by
  let t := Classical.choice standardTruthModel
  exact omega_consistent_universal t.standard (WithUniformTA_valid t.standard t.transparent) A

theorem PA_T_arithmetic_sound {A : Sentence} (arith : A.IsArithmetic) (d : Entails PA_T A) :
    A.natHolds emptyEnv := (arithmetic_exact arith).mp (d.mono (fun _ h => Or.inl h))

theorem PA_T_consistent : ¬ Entails PA_T .bot := PA_T_arithmetic_sound (A := .bot) trivial

theorem PA_T_with_TA_exact {A : Sentence} (arith : A.IsArithmetic) :
    Entails (fun a => PA_T a ∨ TA a) A ↔ A.natHolds emptyEnv :=
  ⟨fun d => (arithmetic_exact arith).mp (d.mono (fun _ h => h.imp_right Or.inl)),
   fun h => Entails.hyp (Or.inr ⟨arith,h⟩)⟩

theorem PA_T_omega_consistency (A : Formula 1) :
    Entails PA_T (.ex A) → ¬ ∀ k, Entails PA_T (A.inst (Term.numeral k)).neg :=
  fun ex neg => omega_consistency A (ex.mono (fun _ h => Or.inl h)) (fun k => (neg k).mono (fun _ h => Or.inl h))

theorem PA_T_omega_consistency_all (A : Formula 1) :
    (∀ k, Entails PA_T (A.inst (Term.numeral k))) → ¬ Entails PA_T (Formula.all A).neg :=
  fun all neg => omega_consistency_all A (fun k => (all k).mono (fun _ h => Or.inl h))
    (neg.mono (fun _ h => Or.inl h))

end CK
