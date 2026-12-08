import TransparentTruthForCK.RelativeProof

namespace CK
namespace Formula

/-- Instantiating a weakened quantifier with the fresh variable recovers its body. -/
theorem fresh_instance (A : Formula (n+1)) :
    (A.subst (Term.liftSubst (fun i => .var i.succ))).inst (.var 0) = A := by
  rw [inst,subst_comp]
  have eq : (fun i : Fin (n+1) => (Term.liftSubst (fun i => .var i.succ) i).subst
      (Fin.cases (.var 0) Term.var)) = Term.var := by
    funext i
    exact Fin.cases rfl (fun _ => rfl) i
  rw [eq,subst_vars]

end Formula

namespace Deriv
variable {A B H : Formula n}

theorem contrapose (d : Deriv [A] B) : Deriv [B.neg] A.neg :=
  .impI ((Deriv.mp (Δ := [B.neg]) .ident d).exchange (.swap ..))

theorem applySingle (d : Deriv Δ A) (b : Deriv [A] B) : Deriv Δ B := by
  simpa using Deriv.cut (Θ := []) d b

theorem freshAll (F : Formula (n+1)) : Deriv [(Formula.all F).weaken] F := by
  have h := Deriv.allE (A := F.subst (Term.liftSubst (fun i => .var i.succ))) Deriv.ident (.var 0)
  rwa [Formula.fresh_instance] at h

theorem freshEx (F : Formula (n+1)) : Deriv [F] (Formula.ex F).weaken := by
  apply Deriv.exI (Term.var 0)
  rw [Formula.fresh_instance]
  exact .ident

theorem negAll (F : Formula (n+1)) : Deriv [(Formula.all F).neg] (.ex F.neg) := by
  have dual : Deriv [(Formula.ex F.neg).neg] (.all F) := by
    apply Deriv.allI
    apply Deriv.dne
    apply Deriv.impI
    exact (Deriv.mp (Δ := [((Formula.ex F.neg).neg).weaken]) .ident (freshEx F.neg)).exchange (.swap ..)
  exact .dne dual.contrapose

private theorem disjunction_clash (a b : Formula n) :
    Deriv [a.neg.conj b.neg,a.disj b] .bot := by
  apply Deriv.exchange (.swap ..)
  apply Deriv.orE
  · exact (Deriv.mp (andL (ident (A := a.neg.conj b.neg))) (.ident (A := a))).exchange (.swap ..)
  · exact (Deriv.mp (andR (ident (A := a.neg.conj b.neg))) (.ident (A := b))).exchange (.swap ..)

/-- Universal quantification distributes over a disjunction with a fixed
disjunct. CK derives this dual of existential distributivity at one occurrence. -/
theorem allDistributes (J : Formula n) (F : Formula (n+1)) :
    Deriv [Formula.all (J.weaken.disj F)] (J.disj (.all F)) := by
  let U := Formula.all (J.weaken.disj F)
  let X := J.disj (.all F)
  have jneg : Deriv [X.neg] J.neg := (orL (B := .all F) ident).contrapose
  have eneg : Deriv [X.neg] (.ex F.neg) :=
    ((orR (A := J) ident).contrapose).applySingle (negAll F)
  have e := (andI jneg eneg).exDistrib
  have contradiction : Deriv [.ex (J.neg.weaken.conj F.neg),U] .bot := by
    apply Deriv.exE
    exact (Deriv.cut (freshAll (J.weaken.disj F)) ((disjunction_clash J.weaken F).exchange (.swap ..))).exchange (.swap ..)
  exact .dne (.impI (Deriv.cut e contradiction))

theorem shiftAll (J : Formula n) (F : Formula (n+1)) :
    Deriv [Formula.all (J.weaken.impl F)] (J.impl (.all F)) := by
  apply Deriv.impI
  apply Deriv.allI
  exact (Deriv.mp (freshAll _) (.ident (A := J.weaken))).exchange (.swap ..)

theorem shiftEx (J : Formula n) (F : Formula (n+1)) :
    Deriv [Formula.all (F.impl J.weaken)] ((Formula.ex F).impl J) := by
  apply Deriv.impI
  apply Deriv.exE
  exact (Deriv.mp (freshAll _) (.ident (A := F))).exchange (.swap ..)

end Deriv
end CK
