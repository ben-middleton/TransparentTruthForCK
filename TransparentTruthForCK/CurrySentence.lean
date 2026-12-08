import TransparentTruthForCK.ArithmeticCongruence
import TransparentTruthForCK.Completeness
import TransparentTruthForCK.StandardModel
import TransparentTruthForCK.Curry

namespace CK.CurrySentence

private def pairTerm (a b : Term n) := ((a.add b).mul (a.add b)).add a
/-- Code of the existential wrapper when its numerical parameter and the code
of its body are both x. The body is quoted as a whole, so this is a polynomial. -/
private def wrapperCode : Term 1 :=
  let x := Term.var (0 : Fin 1)
  let numeralCode := pairTerm (Term.numeral (Coding.pair 0 0)) x
  let equation := pairTerm (Term.numeral 1) (pairTerm (Term.numeral (Coding.termCode x)) numeralCode)
  pairTerm (Term.numeral 9) (pairTerm (Term.numeral 5) (pairTerm equation x))

private def body : Formula 1 := (Formula.truth wrapperCode).neg
private def wrap (f : Formula 1) : Sentence :=
  .ex ((Formula.equal (.var 0) (Term.numeral (Coding.code f))).conj f)
def sentence : Sentence := wrap body

private theorem computed (f : Formula 1) :
    wrapperCode.eval standardArithmetic (fun _ => Coding.code f) = Coding.code (wrap f) := by
  have pair_eval (a b : Term 1) (ρ : Env Nat 1) :
      (pairTerm a b).eval standardArithmetic ρ = Coding.pair (a.eval standardArithmetic ρ) (b.eval standardArithmetic ρ) := rfl
  simp only [wrapperCode,wrap,Coding.code,pair_eval,Term.eval_numeral,Coding.termCode,Coding.numeral_parts]
  rfl

private theorem wrapper_value (M : Model D W) (pa : ∀ s, EqualityAxiom s → M.value s Fin.elim0 M.frame.g) (f : Formula 1) :
    M.value (wrap f) Fin.elim0 = M.value f (extend (PA.num M (Coding.code f)) Fin.elim0) := by
  let k := PA.num M (Coding.code f)
  change M.topology.closure (fun w => ∃ d, M.eqRel d ((Term.numeral _).eval M.arith (extend d Fin.elim0)) w ∧
    M.value f (extend d Fin.elim0) w) = _
  simp only [PA.numeral_value]
  apply region_ext; intro w
  constructor
  · apply M.topology.closure_sub (M.closed f _)
    rintro v ⟨d,eq,h⟩
    exact PA.substitutive M pa (PA.equal_constant M pa eq) f Fin.elim0 v h
  · intro h
    apply M.topology.sub_closure
    exact ⟨k,M.up (.equal (.var 0) (.var 0) : Formula 1) (fun _ => k) (M.frame.least _) (PA.rel_refl M pa k),h⟩

private theorem single_env (d : D) : extend d Fin.elim0 = (fun _ : Fin 1 => d) := by
  funext i
  exact Fin.cases rfl (fun j => j.elim0) i

/-- An explicit arithmetic diagonal for the Curry example in the paper. -/
theorem biconditional : Entails PA_T (sentence.iffF sentence.neg) := by
  apply neighborhood_completeness.mpr
  intro D W M ρ valid
  have unique : ρ = Fin.elim0 := funext fun i => i.elim0
  subst ρ
  have pa s (h : PA s) := valid s (Or.inl h)
  have eqAx s (h : EqualityAxiom s) := pa s h.inPA
  have same := PA.compute M pa wrapperCode (fun _ => Coding.code body)
  rw [computed] at same
  have cast (x y : D) (h : PA.Rel M x y) : M.tr x = M.tr y := by
    apply region_ext; intro w
    exact ⟨PA.substitutive M eqAx h (.truth (.var 0) : Formula 1) Fin.elim0 w,
      PA.substitutive M eqAx (PA.rel_symm M eqAx h) (.truth (.var 0) : Formula 1) Fin.elim0 w⟩
  have disq := (M.root_iffF _ _ Fin.elim0).mp (valid _ (Or.inr ⟨sentence,rfl⟩))
  change M.tr ((Term.numeral _).eval M.arith Fin.elim0) = M.value sentence Fin.elim0 at disq
  rw [PA.numeral_value] at disq
  have env : extend (PA.num M (Coding.code body)) (Fin.elim0 : Env D 0) =
      (fun _ : Fin 1 => PA.num M (Coding.code body)) := single_env _
  apply (M.root_iffF _ _ _).mpr
  calc
    _ = M.value body (extend (PA.num M (Coding.code body)) Fin.elim0) := wrapper_value M eqAx body
    _ = M.frame.arrow (M.tr (wrapperCode.eval M.arith (fun _ => PA.num M (Coding.code body)))) empty := by rw [env]; rfl
    _ = M.frame.arrow (M.value sentence Fin.elim0) empty := congrArg (fun u => M.frame.arrow u empty) ((cast _ _ same).trans disq)
    _ = _ := rfl

theorem contradiction_with_premise : Entails (fun a => PA_T a ∨ a = sentence) .bot := by
  obtain ⟨xs,h,proof⟩ := biconditional
  have forward : Entails PA_T (sentence.impl sentence.neg) := ⟨xs,h,.andL proof⟩
  have premise := Entails.hyp (Γ := fun a => PA_T a ∨ a = sentence) (Or.inr rfl)
  exact ((forward.mono (fun _ h => Or.inl h)).mp premise).mp premise

theorem single_use_underivable : ¬ Entails PA_T sentence.neg :=
  fun one => PA_T_consistent (Entails.curry_one biconditional one)

end CK.CurrySentence
