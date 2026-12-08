import Std

namespace CK

/-- An assignment gives a value to each of the `n` variables in scope.
`extend` puts the newest variable at index zero. A sentence uses the empty assignment. -/
abbrev Env (D : Type) (n : Nat) := Fin n → D

def extend (d : D) (ρ : Env D n) : Env D (n+1) := Fin.cases d ρ

inductive Term (n : Nat) where
  | var : Fin n → Term n
  | zero : Term n
  | succ : Term n → Term n
  | add : Term n → Term n → Term n
  | mul : Term n → Term n → Term n
  deriving DecidableEq, Repr

structure Arithmetic (D : Type) where
  zero : D
  succ : D → D
  add : D → D → D
  mul : D → D → D

def standardArithmetic : Arithmetic Nat := ⟨0, Nat.succ, Nat.add, Nat.mul⟩

namespace Term

def eval (I : Arithmetic D) (ρ : Env D n) : Term n → D
  | .var i => ρ i
  | .zero => I.zero
  | .succ t => I.succ (eval I ρ t)
  | .add t u => I.add (eval I ρ t) (eval I ρ u)
  | .mul t u => I.mul (eval I ρ t) (eval I ρ u)

def numeral : Nat → Term n
  | 0 => .zero
  | k+1 => .succ (numeral k)

@[simp] theorem eval_numeral (ρ : Env Nat n) (k : Nat) :
    eval standardArithmetic ρ (numeral k) = k := by
  induction k with
  | zero => rfl
  | succ k ih => exact congrArg Nat.succ ih

def subst (σ : Fin n → Term m) : Term n → Term m
  | .var i => σ i
  | .zero => .zero
  | .succ t => .succ (subst σ t)
  | .add t u => .add (subst σ t) (subst σ u)
  | .mul t u => .mul (subst σ t) (subst σ u)

@[simp] theorem eval_subst (I : Arithmetic D) (ρ : Env D m)
    (σ : Fin n → Term m) (t : Term n) :
    eval I ρ (subst σ t) = eval I (fun i => eval I ρ (σ i)) t := by
  induction t <;> simp_all [subst, eval]

def shift (t : Term n) : Term (n+1) := subst (fun i => .var i.succ) t

def liftSubst (σ : Fin n → Term m) : Fin (n+1) → Term (m+1) :=
  Fin.cases (.var 0) (fun i => shift (σ i))

@[simp] theorem eval_lift (I : Arithmetic D) (ρ : Env D m)
    (σ : Fin n → Term m) (d : D) :
    (fun i => eval I (extend d ρ) (liftSubst σ i)) =
      extend d (fun i => eval I ρ (σ i)) := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · rfl
  · simp [liftSubst, shift, eval_subst, eval, extend]

end Term

inductive Formula : Nat → Type where
  | atom : Nat → List (Term n) → Formula n
  | equal : Term n → Term n → Formula n
  | truth : Term n → Formula n
  | bot : Formula n
  | top : Formula n
  | conj : Formula n → Formula n → Formula n
  | disj : Formula n → Formula n → Formula n
  | impl : Formula n → Formula n → Formula n
  | all : Formula (n+1) → Formula n
  | ex : Formula (n+1) → Formula n
  deriving Repr

abbrev Sentence := Formula 0

namespace Formula
def neg (A : Formula n) := A.impl .bot
def fusion (A B : Formula n) := (A.impl B.neg).neg
def iffF (A B : Formula n) := (A.impl B).conj (B.impl A)

def subst (σ : Fin n → Term m) : Formula n → Formula m
  | .atom p ts => .atom p (ts.map (Term.subst σ))
  | .equal t u => .equal (t.subst σ) (u.subst σ)
  | .truth t => .truth (t.subst σ)
  | .bot => .bot
  | .top => .top
  | .conj a b => .conj (subst σ a) (subst σ b)
  | .disj a b => .disj (subst σ a) (subst σ b)
  | .impl a b => .impl (subst σ a) (subst σ b)
  | .all a => .all (subst (Term.liftSubst σ) a)
  | .ex a => .ex (subst (Term.liftSubst σ) a)

def weaken (A : Formula n) : Formula (n+1) := A.subst (fun i => .var i.succ)
def inst (A : Formula (n+1)) (t : Term n) : Formula n := A.subst (Fin.cases t Term.var)
end Formula
end CK
