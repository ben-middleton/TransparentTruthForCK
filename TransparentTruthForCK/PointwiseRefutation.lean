import TransparentTruthForCK.CounterValuation
import TransparentTruthForCK.AlgebraSoundness
import TransparentTruthForCK.PointwiseConditional

namespace CK.Counter
open Bounds Cantor
open PointwiseConditional

abbrev Signed := algebra.Pair
noncomputable def upper (x : Fixed) : Signed :=
  ⟨(x,algebra.zero),by exact (congrArg (fun a => algebra.le a algebra.zero) (algebra.tensor_zero x)).mpr (algebra.refl _)⟩

noncomputable def predicate : Nat → List Nat → Signed
  | 0,[n] => upper (atomA n false)
  | 1,[n] => upper (atomA n true)
  | 2,[n] => upper (atomB n false)
  | 3,[n] => upper (atomB n true)
  | 4,[n] => upper (atomE n)
  | 5,[] => upper atomC
  | _,_ => upper bot

noncomputable def model : AlgebraModel Nat Signed where
  algebra := algebra.twistAlgebra.toResiduatedLattice
  invol x := by change algebra.twistAlgebra.neg (algebra.twistAlgebra.neg x) = x; rw [algebra.twist_neg,algebra.twist_neg]; rfl
  distrib := algebra.twistAlgebra.binary_distrib (algebra.twist_bounds distributions)
  inf := algebra.twist.infimum
  sup := algebra.twist.supremum
  glb f a := algebra.twistAlgebra.countableGlb (f := f) (a := a)
  lub f a := algebra.twistAlgebra.countableLub (f := f) (a := a)
  exDistrib := (algebra.twist_bounds distributions).meet_sup
  arith := standardArithmetic
  pred := predicate
  equal := fun _ _ => upper bot
  truth := fun _ => upper bot

theorem positive_fusion (a b : Formula n) (ρ : Env Nat n) :
    (model.value (a.fusion b) ρ).val.1 = times (model.value a ρ).val.1 (model.value b ρ).val.1 := by
  change (algebra.twistAlgebra.neg (algebra.twist.arrow _ (algebra.twistAlgebra.neg _))).val.1 = _
  rw [algebra.twist_neg,algebra.twist_neg]; rfl

private theorem upper_join (x y : Fixed) : algebra.twist.join (upper x) (upper y) = upper (join x y) :=
  Subtype.ext (Prod.ext rfl (meet_bot _))
private theorem upper_inf (f : Nat → Fixed) : algebra.twist.infimum (fun n => upper (f n)) = upper (inf f) :=
  Subtype.ext (Prod.ext rfl sup_bot)
private theorem upper_sup (f : Nat → Fixed) : algebra.twist.supremum (fun n => upper (f n)) = upper (sup f) :=
  Subtype.ext (Prod.ext rfl (inf_const _ 0))

private theorem upper_arrow (x y : Fixed) :
    algebra.twist.arrow (upper x) (upper y) = upper (residual x y) := by
  have z : residual bot bot = top := by
    apply Complete.antisymm (greatest _)
    apply (adjunction ..).mp
    change algebra.le (algebra.tensor algebra.zero _) algebra.zero
    rw [algebra.comm]; exact (congrArg (fun a => algebra.le a algebra.zero) (algebra.tensor_zero top)).mpr (algebra.refl _)
  apply Subtype.ext
  apply Prod.ext
  · change meet _ (residual bot bot) = _; rw [z,meet_top]; rfl
  · exact algebra.tensor_zero x

theorem value_U : model.value U emptyEnv = upper (pure .a top) := by
  change algebra.twist.infimum (fun n => algebra.twist.join (upper (atomA n false)) (upper (atomA n true))) = _
  simp only [upper_join,cover_a,upper_inf,inf_const _ 0]
theorem value_V : model.value V emptyEnv = upper (pure .b top) := by
  change algebra.twist.infimum (fun n => algebra.twist.join (upper (atomB n false)) (upper (atomB n true))) = _
  simp only [upper_join,cover_b,upper_inf,inf_const _ 0]

theorem positive_G : (model.value G emptyEnv).val.1 = leftValue := by
  unfold G
  rw [positive_fusion]
  have ce : model.value (C.impl (.ex E)) emptyEnv = upper (residual atomC (sup atomE)) := by
    change algebra.twist.arrow (upper atomC) (algebra.twist.supremum (fun n => upper (atomE n))) = _
    rw [upper_sup,upper_arrow]
  change times (algebra.twist.meet (model.value U emptyEnv) (model.value (C.impl (.ex E)) emptyEnv)).val.1 (model.value V emptyEnv).val.1 = _
  rw [value_U,value_V,ce]
  change times (meet _ (residual atomC (sup atomE))) _ = _
  have leq : le (pure .a top) (residual atomC (sup atomE)) := by
    apply (adjunction ..).mp; rw [times_comm,ac_cover]; apply Complete.refl
  have eq := Complete.antisymm (meet_left ..) ((le_meet ..).mpr ⟨Complete.refl _,leq⟩)
  exact congrArg (fun x => times x (pure .b top)) eq

theorem positive_H : (model.value H emptyEnv).val.1 = crossJoin := by
  change sup (fun n => join (model.value ((A false).fusion (B true)) (extend n emptyEnv)).val.1
    (model.value ((A true).fusion (B false)) (extend n emptyEnv)).val.1) = _
  simp only [positive_fusion]
  rfl

theorem positive_Q : (model.value Q emptyEnv).val.1 = bot := by
  change sup (fun n => join (model.value ((E.conj (A false)).fusion (B false)) (extend n emptyEnv)).val.1
    (model.value ((E.conj (A true)).fusion (B true)) (extend n emptyEnv)).val.1) = _
  simp only [positive_fusion]
  change sup (fun n => join (matched n false) (matched n true)) = _
  simp only [matched_zero,join_bot,sup_bot]

theorem rejects_K : model.value K emptyEnv ≠ model.algebra.one := by
  intro h
  let rhs := model.value (H.disj (C.impl Q)) emptyEnv
  have cmp : model.algebra.le (model.value G emptyEnv) rhs := by
    have inc := (model.algebra.resid (a := model.value G emptyEnv) (b := model.algebra.one) (c := rhs)).mpr
      (show model.algebra.le model.algebra.one (model.value K emptyEnv) from h ▸ model.algebra.refl _)
    rwa [model.algebra.comm,model.algebra.unit] at inc
  let r := (model.value (C.impl Q) emptyEnv).val.1
  have low : le r (residual atomC (model.value Q emptyEnv).val.1) := meet_left .. 
  rw [positive_Q] at low
  have absent : le (times r atomC) bot := by rw [times_comm]; exact (adjunction ..).mpr low
  apply separates absent
  have c := cmp.1
  change le (model.value G emptyEnv).val.1 (join (model.value H emptyEnv).val.1 r) at c
  rwa [positive_G,positive_H] at c

end CK.Counter

namespace CK.PointwiseConditional
theorem underivable : ¬ Entails (fun _ => False) K := fun d =>
  Counter.rejects_K (Counter.model.entails_sound d emptyEnv (fun _ => False.elim))

theorem pointwise_gap :
    (∀ (D W : Type) (M : Model D W), M.topology = Topology.discrete W →
      ∀ ρ, M.value K ρ M.frame.g) ∧ ¬ Entails (fun _ => False) K :=
  ⟨fun _ _ M disc ρ => valid M disc ρ,underivable⟩
end CK.PointwiseConditional
