import TransparentTruthForCK.GridEquations
import TransparentTruthForCK.FineFilter

namespace CK.Dyadic
private theorem large_evaluation (F : FineFilter I) (p : Polynomial I) (n : Nat)
    (v : I → Nat) (w : Test I → I → Nat) (matchVars : ∀ i, F.large (fun t => w t i = v i)) :
    F.large (fun t => p.onGrid n (w t) = p.onGrid n v) := by
  induction p with
  | lit x => exact F.always _ (fun _ => rfl)
  | read i => exact matchVars i
  | mul a b ha hb =>
    apply F.up _ (F.both ha hb)
    rintro t ⟨aa,bb⟩; simp only [Polynomial.onGrid,aa,bb]
  | imp a b ha hb =>
    apply F.up _ (F.both ha hb)
    rintro t ⟨aa,bb⟩; simp only [Polynomial.onGrid,aa,bb]

/-- Every set-indexed system of finite expressions in scalar constants, variables,
Łukasiewicz product and residual has a simultaneous solution in the dyadic interval.
A fine filter selects the value of each bounded finite-precision observation.
The uniform error bounds identify the two sides in the interval quotient. -/
theorem scalar_solvable : Coefficients.ScalarSolvable scalars := by
  intro I sys formed
  let p (i : I) := (Polynomial.represents (formed i)).choose
  let w (t : Test I) := (tower p t.1 t.2).choose
  have test (t : Test I) := (tower p t.1 t.2).choose_spec
  let F := Classical.choice (fineFilter_exists I)
  have bounded (n : Nat) (i : I) : F.large (fun t => w t n i ≤ scale n) :=
    F.tail _ ⟨[],n,fun t _ le => ((test t).1 n le).1 i⟩
  let obs (i : I) (n : Nat) := (F.value_exists _ _ (bounded n i)).choose
  have bound i n : obs i n ≤ scale n := (F.value_exists _ _ (bounded n i)).choose_spec.1
  have hit i n : F.large (fun t => w t n i = obs i n) := (F.value_exists _ _ (bounded n i)).choose_spec.2
  have regular i n : Near (obs i (n+1)) (2*obs i n) 1 := by
    have step : F.large (fun t => Near (w t (n+1) i) (2*w t n i) 1) :=
      F.tail _ ⟨[],n+1,fun t _ le => (test t).2 n le i⟩
    obtain ⟨t,h1,h2,h3⟩ := F.witness (F.both (hit i (n+1)) (F.both (hit i n) step))
    rwa [h1,h2] at h3
  let s (i : I) : Approx := ⟨obs i,bound i,1,regular i⟩
  refine ⟨fun i => point (s i),fun i => ?_⟩
  have same : point (s i) = point ((p i).eval s) := by
    apply Quotient.sound (s := Approx.setoid)
    apply Approx.eqv
    refine ⟨(p i).cost+1,fun n => ?_⟩
    rw [Polynomial.eval_level]
    have equation : F.large (fun t => Near (w t n i) ((p i).onGrid n (w t n)) ((p i).cost+1)) :=
      F.tail _ ⟨[i],n,fun t sub le => ((test t).1 n le).2 i (sub i (by simp))⟩
    have evalHit := large_evaluation F (p i) n (fun j => obs j n) (fun t => w t n) (fun j => hit j n)
    obtain ⟨t,h1,h2,h3⟩ := F.witness (F.both (hit i n) (F.both evalHit equation))
    rwa [h1,h2] at h3
  exact same.trans ((Polynomial.represents (formed i)).choose_spec s)

end CK.Dyadic

namespace CK
/-- Standard transparent truth for the full language, with countably many worlds
and a numeral witness at the least world for every existential true there. -/
theorem standardTruthModel : Nonempty StandardTruthModel :=
  Coefficients.standardTruthModel_of_scalars Dyadic.scalars Dyadic.nontrivial Dyadic.scalar_solvable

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
