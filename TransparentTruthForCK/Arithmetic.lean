import TransparentTruthForCK.Soundness
import TransparentTruthForCK.Coding

namespace CK

def emptyEnv : Env D 0 := Fin.elim0
def constantRegion (P : Prop) : Region W := fun _ => P

theorem Frame.arrow_constant (F : Frame W) (P Q : Prop) :
    F.arrow (constantRegion P) (constantRegion Q) = constantRegion (P → Q) := by
  apply region_ext; intro w
  exact ⟨fun h => h F.g w (F.swap (F.root_edge w)), fun h _ _ _ => h⟩

theorem Topology.all_constant (T : Topology W) (P : D → Prop) :
    allRegion T (fun d => constantRegion (P d)) = constantRegion (∀ d, P d) := by
  apply region_ext; intro w
  exact ⟨T.interior_sub _ w, fun h => ⟨full,T.full_open,trivial,fun _ _ => h⟩⟩

theorem Topology.ex_constant (T : Topology W) (P : D → Prop) :
    exRegion T (fun d => constantRegion (P d)) = constantRegion (∃ d, P d) := by
  apply region_ext; intro w
  constructor
  · intro h
    obtain ⟨_,_,hx⟩ := h full T.full_open trivial
    exact hx
  · exact T.sub_closure _ w

namespace Formula

/-- The pure language of arithmetic with identity as its only predicate. -/
def IsArithmetic : Formula n → Prop
  | .atom .. | .truth _ => False
  | .equal .. | .bot | .top => True
  | .conj a b | .disj a b | .impl a b => a.IsArithmetic ∧ b.IsArithmetic
  | .all a | .ex a => a.IsArithmetic

/-- Classical semantics on the standard natural numbers for the arithmetic fragment. -/
def natHolds (A : Formula n) (ρ : Env Nat n) : Prop :=
  match A with
  | .atom .. | .truth _ | .bot => False
  | .top => True
  | .equal t u => t.eval standardArithmetic ρ = u.eval standardArithmetic ρ
  | .conj a b => natHolds a ρ ∧ natHolds b ρ
  | .disj a b => natHolds a ρ ∨ natHolds b ρ
  | .impl a b => natHolds a ρ → natHolds b ρ
  | .all a => ∀ d, natHolds a (extend d ρ)
  | .ex a => ∃ d, natHolds a (extend d ρ)

end Formula

structure StandardArithmetic (M : Model Nat W) : Prop where
  operations : M.arith = standardArithmetic
  identity : ∀ x y w, M.eqRel x y w ↔ x = y

namespace StandardArithmetic
variable {M : Model Nat W} (S : StandardArithmetic M)
include S

theorem value_arithmetic {A : Formula n} (arith : A.IsArithmetic) (ρ : Env Nat n) :
    M.value A ρ = constantRegion (A.natHolds ρ) := by
  induction A with
  | atom | truth => contradiction
  | equal t u =>
    apply region_ext; intro w
    change M.eqRel _ _ w ↔ _ = _
    rw [S.operations]
    apply S.identity
  | top | bot => rfl
  | conj a b ha hb =>
    change inter (M.value a ρ) (M.value b ρ) = _
    rw [ha arith.1, hb arith.2]; rfl
  | disj a b ha hb =>
    change union (M.value a ρ) (M.value b ρ) = _
    rw [ha arith.1, hb arith.2]; rfl
  | impl a b ha hb =>
    change M.frame.arrow (M.value a ρ) (M.value b ρ) = _
    rw [ha arith.1, hb arith.2]; exact M.frame.arrow_constant _ _
  | all a ha =>
    change allRegion M.topology (fun d => M.value a (extend d ρ)) = _
    simp only [ha arith]; exact M.topology.all_constant _
  | ex a ha =>
    change exRegion M.topology (fun d => M.value a (extend d ρ)) = _
    simp only [ha arith]; exact M.topology.ex_constant _

theorem value_close (A : Formula n) (ρ : Env Nat n) :
    M.value (A.close ρ) emptyEnv = M.value A ρ := by
  simp only [Formula.close, Model.value, eval_subst, S.operations, Term.eval_numeral]

theorem value_numeral_instance (A : Formula (n+1)) (k : Nat) (ρ : Env Nat n) :
    M.value (A.inst (Term.numeral k)) ρ = M.value A (extend k ρ) := by
  simp only [Model.value, eval_inst, S.operations, Term.eval_numeral]

end StandardArithmetic
end CK
