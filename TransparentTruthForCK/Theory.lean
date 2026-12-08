import TransparentTruthForCK.Uniform

namespace CK
namespace Formula
theorem arithmetic_subst {A : Formula n} (h : A.IsArithmetic) (σ : Fin n → Term m) :
    (A.subst σ).IsArithmetic := by
  induction A generalizing m <;> simp_all [subst,IsArithmetic]

theorem nat_subst (A : Formula n) (σ : Fin n → Term m) (ρ : Env Nat m) :
    (A.subst σ).natHolds ρ ↔ A.natHolds (fun i => (σ i).eval standardArithmetic ρ) := by
  induction A generalizing m <;> simp_all [natHolds,subst]

theorem nat_inst (A : Formula (n+1)) (t : Term n) (ρ : Env Nat n) :
    (A.inst t).natHolds ρ ↔ A.natHolds (extend (t.eval standardArithmetic ρ) ρ) := by
  rw [inst,nat_subst]
  have eq : (fun i : Fin (n+1) => ((Fin.cases (motive := fun _ => Term n) t Term.var i) : Term n).eval standardArithmetic ρ) =
      extend (t.eval standardArithmetic ρ) ρ := by
    funext i; exact Fin.cases rfl (fun _ => rfl) i
  rw [eq]

private def successorSubst : Fin (n+1) → Term (n+1) :=
  Fin.cases ((Term.var 0).succ) (fun i => .var i.succ)

def inductionAxiom (A : Formula (n+1)) : Sentence :=
  (((A.inst .zero).conj (.all (A.impl (A.subst successorSubst)))).impl (.all A)).universalClosure

theorem induction_valid {M : Model Nat W} (S : StandardArithmetic M) {A : Formula (n+1)}
    (h : A.IsArithmetic) : M.value A.inductionAxiom emptyEnv M.frame.g := by
  apply (root_universalClosure M _).mpr; intro ρ
  rw [S.value_arithmetic (A := ((A.inst .zero).conj (.all (A.impl (A.subst successorSubst)))).impl (.all A))
    ⟨⟨arithmetic_subst h _,h,arithmetic_subst h _⟩,h⟩]
  intro ⟨base,step⟩ k
  induction k with
  | zero => exact (nat_inst A .zero ρ).mp base
  | succ k ih =>
    have s := (nat_subst A successorSubst _).mp (step k ih)
    have eq : (fun i => (successorSubst i).eval standardArithmetic (extend k ρ)) = extend (k+1) ρ := by
      funext i; exact Fin.cases rfl (fun _ => rfl) i
    rwa [eq] at s

end Formula

private def x : Term 2 := .var 1
private def y : Term 2 := .var 0

/-- The nonlogical premises of PA in CK. Leibniz substitution applies
to formulas in the truth language and induction applies to arithmetic formulas. -/
inductive PA : Sentence → Prop where
  | refl (t : Term n) : PA (Formula.equal t t).universalClosure
  | subst (A : Formula (n+1)) (t u : Term n) :
      PA ((Formula.equal t u).impl ((A.inst t).impl (A.inst u))).universalClosure
  | decision : PA ((Formula.equal x y).disj (Formula.equal x y).neg).universalClosure
  | succNonzero : PA (Formula.equal (Term.var (0 : Fin 1)).succ .zero).neg.universalClosure
  | succInj : PA ((Formula.equal x.succ y.succ).impl (.equal x y)).universalClosure
  | addZero : PA (Formula.equal ((Term.var (0 : Fin 1)).add .zero) (.var 0)).universalClosure
  | addSucc : PA (Formula.equal (x.add y.succ) (x.add y).succ).universalClosure
  | mulZero : PA (Formula.equal ((Term.var (0 : Fin 1)).mul .zero) .zero).universalClosure
  | mulSucc : PA (Formula.equal (x.mul y.succ) ((x.mul y).add x)).universalClosure
  | induction {A : Formula (n+1)} : A.IsArithmetic → PA A.inductionAxiom

theorem PA.valid {M : Model Nat W} (S : StandardArithmetic M) {A : Sentence}
    (p : PA A) : M.value A emptyEnv M.frame.g := by
  have ar {n : Nat} (B : Formula n) (h : B.IsArithmetic) (v : ∀ ρ, B.natHolds ρ) :
      M.value B.universalClosure emptyEnv M.frame.g := by
    apply (root_universalClosure M B).mpr; intro ρ
    rw [S.value_arithmetic h]; apply v
  cases p with
  | induction h => exact Formula.induction_valid S h
  | subst B t u =>
    apply (root_universalClosure M _).mpr; intro ρ
    apply (M.frame.root_arrow (M.up _ ρ)).mpr
    intro w equality
    have eq := (S.identity _ _ w).mp equality
    have same : M.value (B.inst t) ρ = M.value (B.inst u) ρ := by
      simp only [Model.value,eval_inst,eq]
    have root := (M.frame.root_arrow (M.up (B.inst u) ρ)).mpr (show Sub (M.value (B.inst t) ρ)
        (M.value (B.inst u) ρ) by rw [same]; exact fun _ => id)
    exact M.up ((B.inst t).impl (B.inst u)) ρ (M.frame.least _) root
  | decision => exact ar _ ⟨trivial,trivial,trivial⟩ fun _ => Classical.em _
  | succNonzero => exact ar _ ⟨trivial,trivial⟩ fun _ => Nat.succ_ne_zero _
  | succInj => exact ar _ ⟨trivial,trivial⟩ fun _ => Nat.succ.inj
  | refl | addZero | addSucc | mulZero | mulSucc => exact ar _ trivial fun _ => rfl

def TA (A : Sentence) := A.IsArithmetic ∧ A.natHolds emptyEnv

def PA_T (A : Sentence) := PA A ∨ ∃ B, A = disquotation B

def WithUniformTA (A : Sentence) := PA_T A ∨ TA A ∨ ∃ (n : Nat) (B : Formula n), A = uniformDisquotation B

theorem PA_T_valid {M : Model Nat W} (S : StandardArithmetic M) (tr : Transparent M)
    (A : Sentence) (h : PA_T A) : M.value A emptyEnv M.frame.g := by
  rcases h with pa | ⟨b,rfl⟩
  · exact pa.valid S
  · exact (S.transparent_iff_disquotation.mp tr) b

theorem WithUniformTA_valid {M : Model Nat W} (S : StandardArithmetic M) (tr : Transparent M)
    (A : Sentence) (h : WithUniformTA A) : M.value A emptyEnv M.frame.g := by
  rcases h with pa | ⟨arith,v⟩ | ⟨n,b,rfl⟩
  · exact PA_T_valid S tr _ pa
  · rw [S.value_arithmetic arith]; exact v
  · exact uniformDisquotation_valid S tr b

theorem arithmetic_consequences {M : Model Nat W} (S : StandardArithmetic M) (tr : Transparent M)
    {A : Sentence} (h : A.IsArithmetic) : Entails WithUniformTA A ↔ A.natHolds emptyEnv :=
  S.true_arithmetic_iff (WithUniformTA_valid S tr) (fun _ a v => Or.inr (Or.inl ⟨a,v⟩)) h

end CK
