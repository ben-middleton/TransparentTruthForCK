import TransparentTruthForCK.CounterProduct

namespace CK.Counter
open Bounds Cantor

noncomputable def mul (x y : Tuple) : Tuple :=
  sup (fun i => sup (fun j => kernel i j (x i) (y j)))

theorem mul_comm (x y : Tuple) : mul x y = mul y x := by
  unfold mul
  rw [sup_swap]
  exact congrArg sup (funext fun j => congrArg sup (funext fun i => kernel_comm i j _ _))

private theorem sum_maps {A B I : Type} [Complete A] [Complete B] (g : I → A → B)
    (h : ∀ i, Preserves (g i)) : Preserves (fun x => sup (fun i => g i x)) := by
  intro J f
  calc
    _ = sup (fun i => sup (fun j => g i (f j))) := congrArg sup (funext fun i => h i f)
    _ = _ := sup_swap ..

theorem mul_right (x : Tuple) : Preserves (mul x) := by
  apply sum_maps
  intro i
  apply sum_maps
  intro j J f
  exact kernel_preserves i j (x i) (fun t => f t j)

theorem mul_left (x : Tuple) : Preserves (fun y => mul y x) := by
  intro I f
  exact (mul_comm _ _).trans ((mul_right x f).trans (congrArg sup (funext fun i => mul_comm _ _)))

@[simp] theorem mul_bot (x : Tuple) : mul x bot = bot := preserve_bot (mul_right x)
@[simp] theorem bot_mul (x : Tuple) : mul bot x = bot := (mul_comm ..).trans (mul_bot x)

theorem kernel_left_zero (i j : Grade) (y : Data j) : kernel i j bot y = bot :=
  (kernel_comm ..).trans (preserve_bot (kernel_preserves j i y))

theorem mul_pure (i j : Grade) (a : Data i) (b : Data j) :
    mul (pureAt i a) (pureAt j b) = kernel i j a b := by
  unfold mul
  have reduce (k : Grade) : sup (fun l => kernel k l (pureAt i a k) (pureAt j b l)) = kernel k j (pureAt i a k) b :=
    single_sup j b (fun l => kernel k l (pureAt i a k)) (fun l => preserve_bot (kernel_preserves k l _))
  exact (congrArg sup (funext reduce)).trans (single_sup i a (fun k x => kernel k j x b) (fun k => kernel_left_zero ..))

noncomputable def pureUnit : Tuple := pureAt .unit True
theorem mul_unit (x : Tuple) : mul pureUnit x = x := by
  calc
    _ = mul pureUnit (sup (fun i => pureAt i (x i))) := congrArg _ (decompose x).symm
    _ = sup (fun i => mul pureUnit (pureAt i (x i))) := mul_right .. 
    _ = sup (fun i => pureAt i (x i)) := congrArg sup (funext fun i => (mul_pure ..).trans (by cases i <;> exact guard_yes _))
    _ = x := decompose x

@[simp] private theorem mul_guard_l (p : Prop) (a b : Tuple) : mul (guard p a) b = guard p (mul a b) := by
  by_cases h : p <;> simp [guard,h]
@[simp] private theorem mul_guard_r (p : Prop) (a b : Tuple) : mul a (guard p b) = guard p (mul a b) := by
  by_cases h : p <;> simp [guard,h]
@[simp] private theorem guard_bot (p : Prop) : guard p (bot : Tuple) = bot := by by_cases h : p <;> simp [guard,h]
private theorem ab_triple (u v : Open) :
    (occupied (meet u v) ∨ occupied u ∧ occupied v) = (occupied u ∧ occupied v) :=
  propext ⟨fun h => h.elim (fun ⟨s,m⟩ => ⟨⟨s,((holds_meet ..).mp m).1⟩,s,((holds_meet ..).mp m).2⟩) id,Or.inr⟩

private theorem assoc_raw (i j k : Grade) (x : Data i) (y : Data j) (z : Data k) :
    mul (kernel i j x y) (pureAt k z) = mul (pureAt i x) (kernel j k y z) := by
  have exchange_guards (p q : Prop) (a : Tuple) : guard p (guard q a) = guard q (guard p a) := by
    by_cases h : p <;> by_cases e : q <;> simp [h,e,guard]
  cases i <;> cases j <;> cases k <;>
    simp only [kernel,mul_guard_l,mul_guard_r,mul_bot,bot_mul,guard_bot,mul_pure,ab_triple,different_const]
  all_goals first | rfl | apply exchange_guards | rw [mul_pure,kernel] | skip

theorem sup_mul (f : I → Tuple) (z : Tuple) : mul (sup f) z = sup (fun i => mul (f i) z) := mul_left z f

theorem mul_assoc (x y z : Tuple) : mul (mul x y) z = mul x (mul y z) := by
  have single_case (i j k : Grade) (a : Data i) (b : Data j) (c : Data k) :
      mul (mul (pureAt i a) (pureAt j b)) (pureAt k c) = mul (pureAt i a) (mul (pureAt j b) (pureAt k c)) := by
    simp only [mul_pure]; exact assoc_raw .. 
  have extend_right (i j : Grade) (a : Data i) (b : Data j) :
      mul (mul (pureAt i a) (pureAt j b)) z = mul (pureAt i a) (mul (pureAt j b) z) := by
    conv => lhs; rw [← decompose z]
    conv => rhs; rw [← decompose z]
    rw [mul_right,mul_right,mul_right]
    exact congrArg sup (funext fun k => single_case i j k a b (z k))
  have extend_mid (i : Grade) (a : Data i) : mul (mul (pureAt i a) y) z = mul (pureAt i a) (mul y z) := by
    conv => lhs; rw [← decompose y]
    conv => rhs; rw [← decompose y]
    rw [mul_right,sup_mul,sup_mul,mul_right]
    exact congrArg sup (funext fun j => extend_right i j a (y j))
  conv => lhs; rw [← decompose x]
  conv => rhs; rw [← decompose x]
  rw [sup_mul,sup_mul,sup_mul]
  exact congrArg sup (funext fun i => extend_mid i (x i))

end CK.Counter
