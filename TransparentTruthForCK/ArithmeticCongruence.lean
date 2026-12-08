import TransparentTruthForCK.Theory

namespace CK
/-- The equality axioms used as additional CK premises are reflexivity, the
object-language decision axiom for equality, and substitution in every formula
context. PA includes all three. -/
inductive EqualityAxiom : Sentence → Prop where
  | refl (t : Term n) : EqualityAxiom (Formula.equal t t).universalClosure
  | subst (a : Formula (n+1)) (t u : Term n) :
      EqualityAxiom ((Formula.equal t u).impl ((a.inst t).impl (a.inst u))).universalClosure
  | decision : EqualityAxiom ((Formula.equal (.var 1) (.var 0) : Formula 2).disj
      (Formula.equal (.var 1) (.var 0)).neg).universalClosure

theorem EqualityAxiom.inPA {a : Sentence} (h : EqualityAxiom a) : PA a := by
  cases h with
  | refl t => exact .refl t
  | subst f t u => exact .subst f t u
  | decision => exact .decision

namespace PA
variable (M : Model D W) (theory : ∀ s, EqualityAxiom s → M.value s Fin.elim0 M.frame.g)
def Rel (d e : D) := M.eqRel d e M.frame.g
def num : Nat → D | 0 => M.arith.zero | k+1 => M.arith.succ (num k)

theorem numeral_value (k : Nat) (ρ : Env D n) : (Term.numeral k).eval M.arith ρ = num M k := by
  induction k <;> simp_all [Term.numeral,Term.eval,num]

include theory in
theorem rel_refl (d : D) : Rel M d d :=
  (root_universalClosure M _).mp (theory _ (.refl (.var (0 : Fin 1)))) (fun _ => d)

include theory in
theorem equal_constant {d e : D} {w : W} (h : M.eqRel d e w) : Rel M d e := by
  have yes := (root_universalClosure M _).mp (theory _ .decision) (extend e (fun _ => d))
  rcases yes with yes|no
  · exact yes
  · exact ((M.frame.root_arrow (M.up .bot _)).mp no w h).elim

include theory in
theorem substitutive {d e : D} (de : Rel M d e) (A : Formula (n+1)) (ρ : Env D n) :
    Sub (M.value A (extend d ρ)) (M.value A (extend e ρ)) := by
  let σ : Fin n → Term (n+2) := fun i => .var i.succ.succ
  let C := A.subst (Term.liftSubst σ)
  let v := extend e (extend d ρ)
  let dx : Term (n+2) := .var 1
  let ex : Term (n+2) := .var 0
  have schema := (root_universalClosure M _).mp (theory _ (.subst C dx ex)) v
  have impl := schema M.frame.g M.frame.g (M.frame.root_edge _) de
  have ext := (M.frame.root_arrow (M.up (C.inst ex) v)).mp impl
  have cast (t : Term (n+2)) : M.value (C.inst t) v = M.value A (extend (t.eval M.arith v) ρ) := by
    simp only [Model.value,eval_inst,C,eval_subst,Term.eval_lift]
    rfl
  change Sub (M.value (C.inst dx) v) (M.value (C.inst ex) v) at ext
  rw [cast dx,cast ex] at ext
  exact ext

include theory in
theorem rel_symm {d e : D} (h : Rel M d e) : Rel M e d :=
  substitutive M theory h (.equal (.var 0) (.var 1) : Formula 2) (fun _ => d) _ (rel_refl M theory d)

include theory in
theorem rel_trans {d e f : D} (h : Rel M d e) (k : Rel M e f) : Rel M d f :=
  substitutive M theory k (.equal (.var 1) (.var 0) : Formula 2) (fun _ => d) _ h

include theory in
theorem term_congr {d e : D} (de : Rel M d e) (t : Term (n+1)) (ρ : Env D n) :
    Rel M (t.eval M.arith (extend d ρ)) (t.eval M.arith (extend e ρ)) := by
  let b := t.eval M.arith (extend d ρ)
  let s : Fin n → Term (n+1) := fun i => .var i.succ
  let A : Formula ((n+1)+1) := .equal (.var 1) (t.subst (Term.liftSubst s))
  have eq z : M.value A (extend z (extend b ρ)) = M.eqRel b (t.eval M.arith (extend z ρ)) := by
    simp only [A,Model.value,eval,Term.eval_subst,Term.eval_lift]; rfl
  have h := substitutive M theory de A (extend b ρ)
  rw [eq,eq] at h
  exact h _ (rel_refl M theory b)

include theory in
theorem succ_congr {d e : D} (h : Rel M d e) : Rel M (M.arith.succ d) (M.arith.succ e) :=
  term_congr M theory h ((Term.var (0 : Fin 1)).succ) Fin.elim0

include theory in
theorem add_congr {a b c d : D} (h : Rel M a b) (k : Rel M c d) :
    Rel M (M.arith.add a c) (M.arith.add b d) :=
  rel_trans M theory (term_congr M theory h ((Term.var (0 : Fin 2)).add (.var 1)) (fun _ => c))
    (term_congr M theory k ((Term.var (1 : Fin 2)).add (.var 0)) (fun _ => b))

include theory in
theorem mul_congr {a b c d : D} (h : Rel M a b) (k : Rel M c d) :
    Rel M (M.arith.mul a c) (M.arith.mul b d) :=
  rel_trans M theory (term_congr M theory h ((Term.var (0 : Fin 2)).mul (.var 1)) (fun _ => c))
    (term_congr M theory k ((Term.var (1 : Fin 2)).mul (.var 0)) (fun _ => b))

variable (pa : ∀ s, PA s → M.value s Fin.elim0 M.frame.g)
private theorem equality_valid (pa : ∀ s, PA s → M.value s Fin.elim0 M.frame.g)
    (s : Sentence) (h : EqualityAxiom s) : M.value s Fin.elim0 M.frame.g := pa s h.inPA

include pa in
theorem add_num (a b : Nat) : Rel M (M.arith.add (num M a) (num M b)) (num M (a+b)) := by
  induction b with
  | zero => exact (root_universalClosure M _).mp (pa _ .addZero) (fun _ => num M a)
  | succ b ih =>
    exact rel_trans M (equality_valid M pa) ((root_universalClosure M _).mp (pa _ .addSucc) (extend (num M b) (fun _ => num M a)))
      (succ_congr M (equality_valid M pa) ih)

include pa in
theorem mul_num (a b : Nat) : Rel M (M.arith.mul (num M a) (num M b)) (num M (a*b)) := by
  induction b with
  | zero => exact (root_universalClosure M _).mp (pa _ .mulZero) (fun _ => num M a)
  | succ b ih =>
    have axiomMul := (root_universalClosure M _).mp (pa _ .mulSucc) (extend (num M b) (fun _ => num M a))
    exact rel_trans M (equality_valid M pa) axiomMul (rel_trans M (equality_valid M pa) (add_congr M (equality_valid M pa) ih (rel_refl M (equality_valid M pa) _)) (add_num M pa ..))

include pa in
theorem compute (t : Term n) (ρ : Env Nat n) : Rel M (t.eval M.arith (fun i => num M (ρ i)))
    (num M (t.eval standardArithmetic ρ)) := by
  induction t with
  | var | zero => exact rel_refl M (equality_valid M pa) _
  | succ _ ih => exact succ_congr M (equality_valid M pa) ih
  | add x y l r => exact rel_trans M (equality_valid M pa) (add_congr M (equality_valid M pa) l r) (add_num M pa ..)
  | mul x y l r => exact rel_trans M (equality_valid M pa) (mul_congr M (equality_valid M pa) l r) (mul_num M pa ..)

end PA
end CK
