import TransparentTruthForCK.Deduction
import TransparentTruthForCK.Neighborhood

namespace CK
namespace Model
variable (M : Model D W)

/-- The empty antecedent denotes the monoid unit, the full region. -/
def context (M : Model D W) (ρ : Env D n) : List (Formula n) → Region W
  | [] => full
  | a :: as => M.frame.prod (M.value a ρ) (M.context ρ as)

theorem context_eq_pack (Δ : List (Formula n)) (ρ : Env D n) :
    M.context ρ Δ = M.value (Formula.product Δ) ρ := by
  induction Δ with
  | nil => rfl
  | cons a as ih => rw [context, Formula.product, M.value_fusion, ih]

theorem context_up (ρ : Env D n) (Δ : List (Formula n)) : M.frame.Up (M.context ρ Δ) := by
  rw [M.context_eq_pack]; exact M.up _ _
theorem context_open (ρ : Env D n) (Δ : List (Formula n)) :
    M.topology.IsOpen (M.context ρ Δ) := by
  rw [M.context_eq_pack]; exact M.isOpen _ _

theorem context_append (ρ : Env D n) (Δ Θ : List (Formula n)) :
    M.context ρ (Δ ++ Θ) = M.frame.prod (M.context ρ Δ) (M.context ρ Θ) := by
  induction Δ with
  | nil =>
    change M.context ρ Θ = M.frame.prod full (M.context ρ Θ)
    rw [M.frame.prod_comm, M.frame.prod_unit (M.context_up ρ Θ)]
  | cons a as ih =>
    simp only [List.cons_append,context,ih,M.frame.prod_assoc]

theorem context_perm (ρ : Env D n) {Δ Θ : List (Formula n)} (p : Δ.Perm Θ) :
    M.context ρ Δ = M.context ρ Θ := by
  induction p with
  | nil => rfl
  | cons _ _ ih => simp only [context, ih]
  | swap a b as =>
    simp only [context, ← M.frame.prod_assoc]
    rw [M.frame.prod_comm (M.value b ρ) (M.value a ρ)]
  | trans _ _ h k => exact h.trans k

theorem context_weaken (ρ : Env D n) (d : D) (Δ : List (Formula n)) :
    M.context (extend d ρ) (Δ.map Formula.weaken) = M.context ρ Δ := by
  induction Δ with
  | nil => rfl
  | cons a as ih => simp only [List.map_cons,context,ih, value, eval_weaken]

theorem sound {Δ : List (Formula n)} {A : Formula n} (h : Deriv Δ A) :
    ∀ ρ, Sub (M.context ρ Δ) (M.value A ρ) := by
  induction h with
  | ident =>
    intro ρ; rw [context, context, M.frame.prod_unit (M.up _ _)]; exact fun _ x => x
  | exchange p _ ih => intro ρ; rw [← M.context_perm ρ p]; exact ih ρ
  | weak _ ih =>
    rintro ρ w ⟨u,v,e,_,h⟩
    exact ih ρ w (M.context_up ρ _ (M.frame.output_left (M.frame.swap e)) h)
  | cut _ _ ih ik =>
    intro ρ; rw [M.context_append]
    exact fun w z => ik ρ w (M.frame.prod_mono (ih ρ) (fun _ x => x) w z)
  | @impI n A B Δ _ ih =>
    intro ρ; change Sub _ (M.frame.arrow _ _)
    rw [← M.frame.residuation]
    rw [M.frame.prod_comm]; exact ih ρ
  | mp _ _ ih ik =>
    intro ρ; rw [M.context_append]
    rintro w ⟨u,v,e,hu,hv⟩; exact ih ρ u hu v w e (ik ρ v hv)
  | dne _ ih => intro ρ w h; exact (M.frame.neg_neg (M.up _ ρ) w).mp (ih ρ w h)
  | andI _ _ ih ik => intro ρ w h; exact ⟨ih ρ w h, ik ρ w h⟩
  | andL _ ih => intro ρ w h; exact (ih ρ w h).1
  | andR _ ih => intro ρ w h; exact (ih ρ w h).2
  | orL _ ih => intro ρ w h; exact Or.inl (ih ρ w h)
  | orR _ ih => intro ρ w h; exact Or.inr (ih ρ w h)
  | orE _ _ ih ik =>
    rintro ρ w ⟨u,v,e,(ha|hb),hv⟩
    · exact ih ρ w ⟨u,v,e,ha,hv⟩
    · exact ik ρ w ⟨u,v,e,hb,hv⟩
  | topI => intro _ _ _; trivial
  | botE _ ih => intro ρ w h; exact (ih ρ w h).elim
  | distrib _ ih =>
    intro ρ w h
    obtain ⟨hh,(ha|hb)⟩ := ih ρ w h
    · exact Or.inl ⟨hh, ha⟩
    · exact Or.inr ⟨hh, hb⟩
  | allI _ ih =>
    intro ρ; apply M.topology.sub_interior (M.context_open _ _)
    intro w h d; apply ih (extend d ρ); rwa [M.context_weaken]
  | allE _ t ih =>
    intro ρ w h; rw [value, eval_inst]
    exact M.topology.interior_sub _ w (ih ρ w h) (t.eval M.arith ρ)
  | exI t _ ih =>
    intro ρ w h; apply M.topology.sub_closure; refine ⟨t.eval M.arith ρ, ?_⟩
    simpa only [value, eval_inst] using ih ρ w h
  | @exE n C Δ A _ ih =>
    intro ρ; change Sub (M.frame.prod _ _) _
    rw [M.frame.residuation]
    have closedArrow : M.topology.Closed (M.frame.arrow (M.context ρ Δ) (M.value C ρ)) := by
      rw [M.context_eq_pack]; exact M.closed (.impl (Formula.product Δ) C) ρ
    apply M.topology.closure_sub closedArrow
    rintro u ⟨d,ha⟩ v w e hv
    have h := ih (extend d ρ)
    simp only [context, M.context_weaken, value, eval_weaken] at h
    exact h w ⟨u,v,e,ha,hv⟩
  | @exDistrib n H Δ A _ ih =>
    intro ρ w h
    have z := M.topology.inter_closure (M.isOpen H ρ) (A := fun v => ∃ d, M.value A (extend d ρ) v)
      w (ih ρ w h)
    intro U op contains
    obtain ⟨v,hv,hh,d,ha⟩ := z U op contains
    refine ⟨v,hv,d,?_,ha⟩
    simpa only [value,eval_weaken] using hh

theorem entails_sound {Γ : Formula n → Prop} {A : Formula n} (h : Entails Γ A)
    (ρ : Env D n) (prem : ∀ B, Γ B → M.value B ρ M.frame.g) :
    M.value A ρ M.frame.g := by
  obtain ⟨Δ, sub, d⟩ := h
  apply M.sound d ρ
  clear d
  induction Δ with
  | nil => trivial
  | cons B Δ ih =>
    exact ⟨_,_,M.frame.root_edge _,prem B (sub B (by simp)),
      ih (fun X m => sub X (List.mem_cons_of_mem _ m))⟩
end Model
end CK
