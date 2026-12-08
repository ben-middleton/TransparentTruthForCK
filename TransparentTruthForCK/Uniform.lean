import TransparentTruthForCK.Truth

namespace CK
namespace Coding

private def pairTerm (a b : Term n) : Term n :=
  ((a.add b).mul (a.add b)).add a
private def pack (p : Term n × Term n) := pairTerm p.1 p.2

@[simp] private theorem eval_pair (a b : Term n) (ρ : Env Nat n) :
    (pairTerm a b).eval standardArithmetic ρ =
      pair (a.eval standardArithmetic ρ) (b.eval standardArithmetic ρ) := rfl

/-- In a partially closed formula a variable is either still bound or has been
replaced by the numeral of an arithmetic term. -/
private inductive Slot (m n : Nat) where
  | bound : Fin m → Slot m n
  | numeral : Term n → Slot m n

private def Slot.term (ρ : Env Nat n) : Slot m n → Term m
  | .bound i => .var i
  | .numeral t => Term.numeral (t.eval standardArithmetic ρ)

private def Slot.parts : Slot m n → Term n × Term n
  | .bound i => (.numeral (pair 1 i.val),.zero)
  | .numeral t => (.numeral (pair 0 0),t)

private def Slot.shift : Slot m n → Slot (m+1) n
  | .bound i => .bound i.succ
  | .numeral t => .numeral t

private def under (σ : Fin k → Slot m n) : Fin (k+1) → Slot (m+1) n :=
  Fin.cases (.bound 0) (fun i => (σ i).shift)

private theorem shift_numeral (k : Nat) : (Term.numeral (n := m) k).shift = Term.numeral k := by
  induction k <;> simp_all [Term.shift,Term.numeral,Term.subst]

private theorem under_term (σ : Fin k → Slot m n) (ρ : Env Nat n) :
    (fun i => (under σ i).term ρ) = Term.liftSubst (fun i => (σ i).term ρ) := by
  funext i
  refine Fin.cases rfl (fun j => ?_) i
  cases h : σ j <;> simp [under,Term.liftSubst,h,Slot.shift,Slot.term,shift_numeral]
  rfl

private def symbolicParts (σ : Fin k → Slot m n) : Term k → Term n × Term n
  | .var i => (σ i).parts
  | .zero => (.numeral (pair 0 0),.zero)
  | .succ t => ((symbolicParts σ t).1,(symbolicParts σ t).2.succ)
  | .add t u => (pairTerm (.numeral 2) (pairTerm (pack (symbolicParts σ t)) (pack (symbolicParts σ u))),.zero)
  | .mul t u => (pairTerm (.numeral 3) (pairTerm (pack (symbolicParts σ t)) (pack (symbolicParts σ u))),.zero)

@[simp] private theorem eval_zero (ρ : Env Nat n) : Term.eval standardArithmetic ρ .zero = 0 := rfl
@[simp] private theorem eval_succ (ρ : Env Nat n) (t : Term n) :
    Term.eval standardArithmetic ρ t.succ = (Term.eval standardArithmetic ρ t).succ := rfl

private theorem eval_parts (σ : Fin k → Slot m n) (ρ : Env Nat n) (t : Term k) :
    ((symbolicParts σ t).1.eval standardArithmetic ρ,(symbolicParts σ t).2.eval standardArithmetic ρ) =
    termParts (t.subst (fun i => (σ i).term ρ)) := by
  induction t with
  | var i => cases h : σ i <;> simp [symbolicParts,h,Slot.parts,Slot.term,Term.subst,termParts]
  | zero => rfl
  | succ t ih => simp only [symbolicParts,Term.subst,termParts,eval_succ,← ih]
  | add t u ht hu | mul t u ht hu =>
    simp only [symbolicParts,Term.subst,termParts,pack,eval_pair,Term.eval_numeral,eval_zero,
      ← ht,← hu]

private def symbolicTerm (σ : Fin k → Slot m n) (t : Term k) := pack (symbolicParts σ t)

@[simp] private theorem eval_symbolicTerm (σ : Fin k → Slot m n) (ρ : Env Nat n) (t : Term k) :
    (symbolicTerm σ t).eval standardArithmetic ρ = termCode (t.subst (fun i => (σ i).term ρ)) := by
  simp only [symbolicTerm,pack,eval_pair,termCode,← eval_parts σ ρ t]

private def listTerm : List (Term n) → Term n
  | [] => .zero
  | a::as => (pairTerm a (listTerm as)).succ

@[simp] private theorem eval_list (ts : List (Term n)) (ρ : Env Nat n) :
    (listTerm ts).eval standardArithmetic ρ = listCode (ts.map (Term.eval standardArithmetic ρ)) := by
  induction ts <;> simp_all [listTerm,listCode]

private def symbolic (A : Formula k) (σ : Fin k → Slot m n) : Term n :=
  match A with
  | .atom p ts => pairTerm (.numeral 0) (pairTerm (.numeral p) (listTerm (ts.map (symbolicTerm σ))))
  | .equal t u => pairTerm (.numeral 1) (pairTerm (symbolicTerm σ t) (symbolicTerm σ u))
  | .truth t => pairTerm (.numeral 2) (symbolicTerm σ t)
  | .bot => .numeral (pair 3 0)
  | .top => .numeral (pair 4 0)
  | .conj a b => pairTerm (.numeral 5) (pairTerm (symbolic a σ) (symbolic b σ))
  | .disj a b => pairTerm (.numeral 6) (pairTerm (symbolic a σ) (symbolic b σ))
  | .impl a b => pairTerm (.numeral 7) (pairTerm (symbolic a σ) (symbolic b σ))
  | .all a => pairTerm (.numeral 8) (symbolic a (under σ))
  | .ex a => pairTerm (.numeral 9) (symbolic a (under σ))

private theorem eval_symbolic (A : Formula k) (σ : Fin k → Slot m n) (ρ : Env Nat n) :
    (symbolic A σ).eval standardArithmetic ρ = code (A.subst (fun i => (σ i).term ρ)) := by
  induction A generalizing m <;>
    simp_all [symbolic,Formula.subst,code,List.map_map,Function.comp_def,under_term]

/-- For each fixed formula this arithmetic term computes the Gödel code obtained by
substituting the numerals for its free variables, including beneath binders. -/
def substitutionTerm (A : Formula n) : Term n :=
  symbolic A (m := 0) (fun i => .numeral (.var i))

theorem substitutionTerm_correct (A : Formula n) (ρ : Env Nat n) :
    (substitutionTerm A).eval standardArithmetic ρ = code (A.close ρ) :=
  eval_symbolic A _ ρ

end Coding

def uniformDisquotation (A : Formula n) : Sentence :=
  ((Formula.truth (Coding.substitutionTerm A)).iffF A).universalClosure

theorem uniformDisquotation_valid {M : Model Nat W} (S : StandardArithmetic M)
    (tr : Transparent M) (A : Formula n) : M.value (uniformDisquotation A) emptyEnv M.frame.g := by
  apply (root_universalClosure M _).mpr; intro ρ
  apply (M.root_iffF _ _ ρ).mpr
  change M.tr ((Coding.substitutionTerm A).eval M.arith ρ) = _
  rw [S.operations,Coding.substitutionTerm_correct,S.uniform_instances tr]
end CK
