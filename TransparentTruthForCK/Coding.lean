import TransparentTruthForCK.Syntax

namespace CK
namespace Coding

/-- Codes of pairs with coordinate sum `s` range from `s²` through `s² + s`,
strictly below the first code for sum `s + 1`. -/
def pair (a b : Nat) : Nat := (a+b)*(a+b)+a

private theorem pair_lt {a b c d : Nat} (h : a+b < c+d) : pair a b < pair c d := by
  have lo : a+b+1 ≤ c+d := h
  have squares := Nat.mul_le_mul lo lo
  have gap (s : Nat) : s*s+s < (s+1)*(s+1) := by
    rw [Nat.mul_succ,Nat.succ_mul]; omega
  have adjacent := gap (a+b)
  unfold pair; omega

private theorem pair_inj (a b c d : Nat) (h : pair a b = pair c d) :
    a = c ∧ b = d := by
  have s : a+b = c+d := by
    rcases Nat.lt_trichotomy (a+b) (c+d) with lt | eq | gt
    · exact (Nat.ne_of_lt (pair_lt lt) h).elim
    · exact eq
    · exact (Nat.ne_of_lt (pair_lt gt) h.symm).elim
  unfold pair at h
  rw [s] at h
  omega

@[simp] theorem pair_eq {a b c d} : pair a b = pair c d ↔ a = c ∧ b = d :=
  ⟨pair_inj _ _ _ _, fun ⟨h,k⟩ => h ▸ k ▸ rfl⟩

def listCode : List Nat → Nat
  | [] => 0
  | a :: as => (pair a (listCode as)).succ

@[simp] theorem listCode_eq (xs ys) : listCode xs = listCode ys ↔ xs = ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp [listCode]
  | cons x xs ih => cases ys <;> simp [listCode, ih]

/-- Separate the head of a term from its number of leading successors. In this
numbering the code of a numeral is polynomial in its value. -/
def termParts : Term n → Nat × Nat
  | .var i => (pair 1 i.val,0)
  | .zero => (pair 0 0,0)
  | .succ t => ((termParts t).1,(termParts t).2+1)
  | .add t u => (pair 2 (pair (pair (termParts t).1 (termParts t).2)
                               (pair (termParts u).1 (termParts u).2)),0)
  | .mul t u => (pair 3 (pair (pair (termParts t).1 (termParts t).2)
                               (pair (termParts u).1 (termParts u).2)),0)

def termCode (t : Term n) : Nat := pair (termParts t).1 (termParts t).2

private theorem parts_inj (t u : Term n) (h : termParts t = termParts u) : t = u := by
  induction t generalizing u <;> cases u <;>
    simp_all [termParts,Fin.ext_iff]
  case succ.succ a ih b => exact ih b (Prod.ext h.1 h.2)
  case add.add a b ha hb c d =>
    exact ⟨ha c (Prod.ext h.1.1 h.1.2),hb d (Prod.ext h.2.1 h.2.2)⟩
  case mul.mul a b ha hb c d =>
    exact ⟨ha c (Prod.ext h.1.1 h.1.2),hb d (Prod.ext h.2.1 h.2.2)⟩

@[simp] theorem termCode_eq (t u : Term n) : termCode t = termCode u ↔ t = u :=
  ⟨fun h => parts_inj t u (Prod.ext (pair_eq.mp h).1 (pair_eq.mp h).2),fun e => e ▸ rfl⟩

@[simp] theorem numeral_parts (k : Nat) : termParts (Term.numeral (n := n) k) = (pair 0 0,k) := by
  induction k <;> simp_all [Term.numeral,termParts]

private theorem map_termCode_eq (ts us : List (Term n)) :
    ts.map termCode = us.map termCode ↔ ts = us := by
  induction ts generalizing us with
  | nil => cases us <;> simp
  | cons t ts ih => cases us <;> simp [ih]

def code : Formula n → Nat
  | .atom p ts => pair 0 (pair p (listCode (ts.map termCode)))
  | .equal t u => pair 1 (pair (termCode t) (termCode u))
  | .truth t => pair 2 (termCode t)
  | .bot => pair 3 0
  | .top => pair 4 0
  | .conj a b => pair 5 (pair (code a) (code b))
  | .disj a b => pair 6 (pair (code a) (code b))
  | .impl a b => pair 7 (pair (code a) (code b))
  | .all a => pair 8 (code a)
  | .ex a => pair 9 (code a)

@[simp] theorem code_eq (A B : Formula n) : code A = code B ↔ A = B := by
  induction A <;> cases B <;> simp_all [code, map_termCode_eq]

end Coding

def Formula.close (A : Formula n) (ρ : Env Nat n) : Sentence :=
  A.subst (fun i => Term.numeral (ρ i))

def quote (A : Sentence) : Term n := Term.numeral (Coding.code A)

def disquotation (A : Sentence) : Sentence := (.truth (quote A) : Sentence).iffF A

end CK
