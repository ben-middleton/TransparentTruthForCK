import TransparentTruthForCK.Substitution
import TransparentTruthForCK.Coding

namespace CK.Henkin

/-- Numerical parameters stand for fresh individual constants. Specializing
them to arbitrary terms keeps the conservative extension inside CK's syntax. -/
abbrev Params (m : Nat) := Nat → Term m

class Substitution (α : Nat → Type) where
  act : {n m : Nat} → (Fin n → Term m) → α n → α m
  comp : ∀ {n m k} (a : α n) (σ : Fin n → Term m) (τ : Fin m → Term k),
    act τ (act σ a) = act (fun i => (σ i).subst τ) a

instance : Substitution Term := ⟨Term.subst,Term.subst_comp⟩
instance : Substitution Formula := ⟨Formula.subst,Formula.subst_comp⟩

/-- Each expression depends on a finite initial segment of the parameters.
The separate variable assignment allows expressions to be used under binders. -/
structure Expr (α : Nat → Type) [Substitution α] (n : Nat) where
  run : {m : Nat} → Params m → Env (Term m) n → α m
  naturality : ∀ {m k} (p : Params m) (v : Env (Term m) n) (σ : Fin m → Term k),
    Substitution.act σ (run p v) = run (fun i => (p i).subst σ) (fun i => (v i).subst σ)
  finiteSupport : ∃ k, ∀ {m} (p q : Params m) (v : Env (Term m) n),
    (∀ i, i < k → p i = q i) → run p v = run q v

abbrev Form := Expr Formula
abbrev Tm := Expr Term

namespace Expr
variable {α : Nat → Type} [Substitution α]
@[ext] theorem ext {a b : Expr α n} (h : ∀ m (p : Params m) v, a.run p v = b.run p v) : a = b := by
  cases a; cases b
  congr
  funext m p v
  exact h m p v

def plain (a : α n) : Expr α n where
  run _ v := Substitution.act v a
  naturality _ _ _ := Substitution.comp .. 
  finiteSupport := ⟨0,fun _ _ _ _ => rfl⟩

noncomputable def support (a : Expr α n) := a.finiteSupport.choose

theorem agree (a : Expr α n) {m : Nat} {p q : Params m} (v : Env (Term m) n)
    (h : ∀ i, i < a.support → p i = q i) : a.run p v = a.run q v :=
  a.finiteSupport.choose_spec p q v h

def param (i : Nat) : Tm n where
  run p _ := p i
  naturality _ _ _ := rfl
  finiteSupport := ⟨i+1,fun _ _ _ h => h i (by omega)⟩

def variableAt (i : Fin n) : Tm n := plain (Term.var i)

private theorem list_bound (ks : List Nat) {k : Nat} (h : k ∈ ks) :
    k ≤ ks.foldr max 0 := by
  induction ks with
  | nil => simp at h
  | cons a ks ih =>
    rcases List.mem_cons.mp h with rfl|tail
    · exact Nat.le_max_left .. 
    · exact Nat.le_trans (ih tail) (Nat.le_max_right ..)

def applyTerms (a : Expr α n) (s : Env (Tm j) n) : Expr α j where
  run p v := a.run p (fun i => (s i).run p v)
  naturality p v σ := by
    rw [a.naturality]
    congr 1
    funext i
    exact (s i).naturality p v σ
  finiteSupport := by
    let ks := List.ofFn (fun i => (s i).support)
    refine ⟨max a.support (ks.foldr max 0),fun p q v agree => ?_⟩
    have eq i := (s i).agree v (fun l h => agree l (Nat.lt_of_lt_of_le h
      (Nat.le_trans (list_bound ks (List.mem_ofFn.mpr ⟨i,rfl⟩)) (Nat.le_max_right ..))))
    rw [a.agree _ (p := p) (q := q) (fun i h => agree i (Nat.lt_of_lt_of_le h (Nat.le_max_left ..)))]
    exact congrArg (a.run q) (funext eq)

def closed (a : Expr α 0) (p : Params m) := a.run p Fin.elim0

def constExpr (a : Expr α 0) : Expr α n := a.applyTerms Fin.elim0

theorem closed_natural (a : Expr α 0) (p : Params m) (σ : Fin m → Term k) :
    Substitution.act σ (a.closed p) = a.closed (fun i => (p i).subst σ) := by
  change Substitution.act σ (a.run p _) = _
  rw [a.naturality]
  exact congrArg _ (funext (fun i => i.elim0))

def unary (op : ∀ {m}, α m → α m)
    (nat : ∀ {m k} (s : Fin m → Term k) (x : α m),
      Substitution.act s (op x) = op (Substitution.act s x)) (a : Expr α n) : Expr α n where
  run p v := op (a.run p v)
  naturality p v s := by rw [nat,a.naturality]
  finiteSupport := ⟨a.support,fun _ _ v h => congrArg op (a.agree v h)⟩

def binary (op : ∀ {m}, α m → α m → α m)
    (nat : ∀ {m k} (s : Fin m → Term k) (x y : α m),
      Substitution.act s (op x y) = op (Substitution.act s x) (Substitution.act s y))
    (a b : Expr α n) : Expr α n where
  run p v := op (a.run p v) (b.run p v)
  naturality p v s := by rw [nat,a.naturality,b.naturality]
  finiteSupport := ⟨max a.support b.support,fun p q v h =>
    by rw [a.agree v (p := p) (q := q) (fun i l => h i (Nat.lt_of_lt_of_le l (Nat.le_max_left ..))),
           b.agree v (p := p) (q := q) (fun i l => h i (Nat.lt_of_lt_of_le l (Nat.le_max_right ..)))]⟩

end Expr

namespace Form
def top : Form n := Expr.plain Formula.top
def bot : Form n := Expr.plain Formula.bot
def conj : Form n → Form n → Form n := Expr.binary Formula.conj (fun _ _ _ => rfl)
def disj : Form n → Form n → Form n := Expr.binary Formula.disj (fun _ _ _ => rfl)
def impl : Form n → Form n → Form n := Expr.binary Formula.impl (fun _ _ _ => rfl)
def neg (a : Form n) := impl a bot
def fusion (a b : Form n) := neg (impl a (neg b))

private def bind (op : ∀ {m}, Formula (m+1) → Formula m)
    (law : ∀ {m k} (s : Fin m → Term k) a, (op a).subst s = op (a.subst (Term.liftSubst s)))
    (a : Form (n+1)) : Form n where
  run p v := op (a.run (fun i => (p i).shift) (Term.liftSubst v))
  naturality p v s := by
    change (op _).subst s = _
    rw [law]
    change op (Substitution.act (Term.liftSubst s) (a.run _ _)) = _
    rw [a.naturality]
    simp only [Term.subst_shift,Term.lift_comp]
  finiteSupport := ⟨a.support,fun p q v h => congrArg op (a.agree _ (fun i l => congrArg Term.shift (h i l)))⟩

def all {n : Nat} :=  @bind n Formula.all (fun _ _ => rfl)
def ex {n : Nat} :=  @bind n Formula.ex (fun _ _ => rfl)

def inst (a : Form 1) (t : Tm 0) : Form 0 := a.applyTerms (fun _ => t)

theorem inst_closed (a : Form 1) (t : Tm 0) (p : Params m) :
    (inst a t).closed p = a.run p (fun _ => t.closed p) := rfl

/-- A family with support below k is determined by a single finite formula. -/
private def variables (k : Nat) : Params (n+k) :=
  fun i => if h : i < k then Term.var (Fin.natAdd n ⟨i,h⟩) else .zero

def sample (a : Form n) (k : Nat) : Formula (n+k) :=
  a.run (variables k) (fun i => .var (Fin.castAdd k i))

theorem sample_determines (a : Form n) (k : Nat) (bound : a.support ≤ k)
    (p : Params m) (v : Env (Term m) n) :
    (sample a k).subst (Fin.addCases v (fun i => p i.val)) = a.run p v := by
  change Substitution.act _ (a.run _ _) = _
  rw [a.naturality]
  simp only [Term.subst,Fin.addCases_left]
  apply a.agree
  intro i h
  have lt := Nat.lt_of_lt_of_le h bound
  simp only [variables,dif_pos lt,Term.subst,Fin.addCases_right]

noncomputable def code (a : Form n) := Coding.pair a.support (Coding.code (sample a a.support))

theorem code_inj {a b : Form n} (h : code a = code b) : a = b := by
  obtain ⟨same,vals⟩ := Coding.pair_eq.mp h
  rw [← same] at vals
  have eq := (Coding.code_eq _ _).mp vals
  apply Expr.ext
  intro m p v
  rw [← sample_determines a a.support (Nat.le_refl _) p v,eq]
  exact sample_determines b a.support (Nat.le_of_eq same.symm) p v

end Form
end CK.Henkin
