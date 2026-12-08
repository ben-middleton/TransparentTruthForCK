import TransparentTruthForCK.CounterAlgebra

namespace CK.Counter
open Bounds Cantor

theorem top_app {T : I → Type} [∀ i, Complete (T i)] (i : I) : (top : (j : I) → T j) i = top :=
  congrArg inf (funext (fun j : Empty => j.elim))
theorem bot_app {T : I → Type} [∀ i, Complete (T i)] (i : I) : (bot : (j : I) → T j) i = bot :=
  congrArg sup (funext (fun j : Empty => j.elim))
@[simp] theorem prop_top : (top : Prop) = True := propext ⟨fun _ => trivial,fun _ i => i.elim⟩
@[simp] theorem prop_bot : (bot : Prop) = False := propext ⟨fun ⟨i,_⟩ => i.elim,False.elim⟩

theorem left_pure (i : Grade) (a : Data i) (x : Tuple) :
    mul (pureAt i a) x = sup (fun j => kernel i j a (x j)) := by
  calc
    _ = mul (pureAt i a) (sup (fun j => pureAt j (x j))) := congrArg _ (decompose x).symm
    _ = _ := (mul_right _ _).trans (congrArg sup (funext fun j => mul_pure ..))

theorem right_pure (i : Grade) (a : Data i) (x : Tuple) :
    mul x (pureAt i a) = sup (fun j => kernel j i (x j) a) := by
  rw [mul_comm,left_pure]
  exact congrArg sup (funext fun j => kernel_comm ..)

theorem pure_coord (i : Grade) (a : Data i) (k : Grade) :
    (pure i a).val k = sup (fun j => kernel i j a (top : Data j) k) := by
  change mul (pureAt i a) top k = _
  rw [left_pure]
  exact congrArg sup (funext fun j => congrArg (fun x => kernel i j a x k) (top_app j))

theorem pure_preserves (i : Grade) : Preserves (pure i) := by
  intro I f
  exact (congrArg generate (single_preserves i f)).trans (generate_sup _)

theorem pure_join (i : Grade) (x y : Data i) : join (pure i x) (pure i y) = pure i (join x y) := by
  exact (congrArg sup (funext (fun b => by cases b <;> rfl))).trans (pure_preserves i (two x y)).symm

private theorem coord_bound (i : Grade) (x : Data i) (k : Grade) (a : Data k)
    (upper : ∀ j, le (kernel i j x (top : Data j) k) a) : le ((pure i x).val k) a := by
  rw [pure_coord]; exact (Complete.lub ..).mpr upper

@[simp] theorem unit_top : (top : Data .unit) = True := prop_top
@[simp] theorem c_top : (top : Data .c) = True := prop_top

theorem ab_coordinate (x : Data .ab) : (pure .ab x).val .ab = x := by
  apply Complete.antisymm
  · apply coord_bound
    intro j; cases j <;> simp [kernel,pureAt,single,unit_top,c_top,guard_yes,bot_app]
    all_goals first | exact Complete.refl _ | exact least _
  · have h := expands (pureAt .ab x) .ab
    exact (single_same Grade.ab x) ▸ h

theorem a_ac (x : Open) : le ((pure .a x).val .ac) (fun _ : Nat => x) := by
  apply coord_bound
  intro j; cases j <;> simp [kernel,pureAt,single,unit_top,c_top,guard_yes,bot_app]
  all_goals first | exact Complete.refl _ | exact least _

theorem ac_coordinate (x : Data .ac) : (pure .ac x).val .ac = x := by
  apply Complete.antisymm
  · apply coord_bound
    intro j; cases j <;> simp [kernel,pureAt,single,unit_top,c_top,guard_yes,bot_app]
    all_goals first | exact Complete.refl _ | exact least _
  · have h := expands (pureAt .ac x) .ac
    exact (single_same Grade.ac x) ▸ h

theorem ac_support (x : Data .ac) (j : Grade) (h : j ≠ .ac) (k : j ≠ .abc) :
    (pure .ac x).val j = bot := by
  apply Complete.antisymm _ (least _)
  apply coord_bound
  intro g
  cases j <;> cases g <;> simp_all [kernel,pureAt,single,unit_top,c_top,guard_yes,bot_app]
  all_goals exact Complete.refl _

theorem fixed_bot_val : (bot : Fixed).val = bot := congrArg sup (funext (fun x : Empty => x.elim))

theorem annihilate_b (x : Fixed) (b : Open) :
    times x (pure .b b) = bot ↔ mul x.val (pureAt .b b) = bot := by
  have same : (times x (pure .b b)).val = mul x.val (pureAt .b b) := by
    change mul x.val (mul (pureAt .b b) top) = _
    rw [mul_comm (pureAt .b b),← mul_assoc]
    exact congrArg (fun a => mul a _) x.property
  constructor
  · intro eq; rw [← same,eq,fixed_bot_val]
  · intro eq; apply Subtype.ext; rw [same,eq,fixed_bot_val]

theorem empty_ab {x : Fixed} (no : le (times x (pure .c True)) (bot : Fixed)) :
    (x.val .ab).1 = bot := by
  have upper : le (pureAt .ab (x.val .ab)) x.val := (single_le ..).mpr (Complete.refl _)
  have lower := mul_mono_right (pureAt .ab (x.val .ab)) (expands (pureAt .c True))
  have h := Complete.trans (Complete.trans lower (mul_mono_left (pure .c True).val upper)) no
  rw [mul_pure] at h
  change le (guard True (pureAt .abc _)) (bot : Fixed).val at h
  rw [guard_yes,fixed_bot_val] at h
  have i := h Grade.abc
  rw [bot_app] at i
  change (occupied (x.val .ab).1 ∨ (x.val .ab).2) → (bot : Prop) at i
  rw [prop_bot] at i
  apply Complete.antisymm _ (least _)
  intro s hit; exact (i (Or.inl ⟨s,hit⟩)).elim

end CK.Counter
