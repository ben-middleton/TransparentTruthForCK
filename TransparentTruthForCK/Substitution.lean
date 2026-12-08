import TransparentTruthForCK.Calculus

namespace CK
namespace Term

@[simp] theorem subst_vars (t : Term n) : subst var t = t := by
  induction t <;> simp_all [subst]

theorem subst_comp (t : Term n) (σ : Fin n → Term m) (τ : Fin m → Term k) :
    subst τ (subst σ t) = subst (fun i => subst τ (σ i)) t := by
  induction t <;> simp_all [subst]

@[simp] theorem subst_shift (t : Term n) (σ : Fin n → Term m) :
    subst (liftSubst σ) t.shift = (t.subst σ).shift := by
  simp only [shift, subst_comp]
  rfl

theorem lift_comp (σ : Fin n → Term m) (τ : Fin m → Term k) :
    (fun i => (liftSubst σ i).subst (liftSubst τ)) = liftSubst (fun i => (σ i).subst τ) := by
  funext i
  exact Fin.cases rfl (fun j => subst_shift (σ j) τ) i

@[simp] theorem lift_vars : liftSubst (var : Fin n → Term n) = var := by
  funext i
  exact Fin.cases rfl (fun _ => rfl) i

@[simp] theorem inst_shift (t : Term n) (s : Term n) :
    subst (Fin.cases s var) t.shift = t := by
  simpa only [shift,subst_comp] using subst_vars t

end Term

namespace Formula
@[simp] theorem subst_vars (A : Formula n) : subst Term.var A = A := by
  have vars (j : Nat) : Term.subst (Term.var : Fin j → Term j) = id := funext Term.subst_vars
  induction A <;> simp_all [subst,vars]

theorem subst_comp (A : Formula n) (σ : Fin n → Term m) (τ : Fin m → Term k) :
    subst τ (subst σ A) = subst (fun i => (σ i).subst τ) A := by
  induction A generalizing m k <;>
    simp_all [subst,List.map_map,Function.comp_def,Term.subst_comp,Term.lift_comp]

@[simp] theorem subst_weaken (A : Formula n) (σ : Fin n → Term m) :
    subst (Term.liftSubst σ) A.weaken = (subst σ A).weaken := by
  simp only [weaken,subst_comp]
  rfl

theorem subst_inst (A : Formula (n+1)) (t : Term n) (σ : Fin n → Term m) :
    subst σ (A.inst t) = (subst (Term.liftSubst σ) A).inst (t.subst σ) := by
  simp only [inst,subst_comp]
  congr 1
  funext i
  exact Fin.cases rfl (fun j => (Term.inst_shift (σ j) _).symm) i

end Formula

/-- Simultaneous capture-free substitution preserves occurrence-sensitive proofs,
including the two eigenvariable rules. -/
theorem Deriv.substitute {Δ : List (Formula n)} {A : Formula n} (h : Deriv Δ A)
    (σ : Fin n → Term m) : Deriv (Δ.map (Formula.subst σ)) (A.subst σ) := by
  induction h generalizing m with
  | ident => exact .ident
  | exchange perm _ ih => exact .exchange (perm.map _) (ih σ)
  | weak _ ih => exact .weak (ih σ)
  | cut _ _ il ir => simpa only [List.map_append] using (il σ).cut (ir σ)
  | impI _ ih => exact .impI (ih σ)
  | mp _ _ il ir => simpa only [List.map_append] using (il σ).mp (ir σ)
  | dne _ ih => exact .dne (ih σ)
  | andI _ _ il ir => exact .andI (il σ) (ir σ)
  | andL _ ih => exact .andL (ih σ)
  | andR _ ih => exact .andR (ih σ)
  | orL _ ih => exact .orL (ih σ)
  | orR _ ih => exact .orR (ih σ)
  | orE _ _ il ir => exact .orE (il σ) (ir σ)
  | topI => exact .topI
  | botE _ ih => exact .botE (ih σ)
  | distrib _ ih => exact .distrib (ih σ)
  | allI _ ih =>
    apply Deriv.allI
    simpa only [List.map_map,Function.comp_def,Formula.subst_weaken] using ih (Term.liftSubst σ)
  | allE _ t ih => rw [Formula.subst_inst]; exact (ih σ).allE _
  | exI t _ ih => exact .exI _ (Formula.subst_inst .. ▸ ih σ)
  | exE _ ih =>
    apply Deriv.exE
    simpa only [List.map_cons,List.map_map,Function.comp_def,Formula.subst_weaken] using ih (Term.liftSubst σ)
  | exDistrib _ ih =>
    simpa only [Formula.subst,Formula.subst_weaken] using (ih σ).exDistrib

end CK
