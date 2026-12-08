import TransparentTruthForCK.CounterMonoid
import TransparentTruthForCK.TwistRepresentation

namespace CK.Counter
open Bounds Cantor

instance (i : Grade) : Distributed (Data i) := by cases i <;> unfold Data <;> infer_instance

theorem mul_mono_right (a : Tuple) {x y : Tuple} (h : le x y) : le (mul a x) (mul a y) := by
  have joinEq : join x y = y := Complete.antisymm ((le_join ..).mpr ⟨h,Complete.refl _⟩) (join_right ..)
  have inc := below_sup (fun i => mul a (two x y i)) false
  rw [← mul_right a (two x y)] at inc
  change le (mul a x) (mul a (join x y)) at inc
  rwa [joinEq] at inc

theorem mul_mono_left (a : Tuple) {x y : Tuple} (h : le x y) : le (mul x a) (mul y a) := by
  rw [mul_comm x,mul_comm y]; exact mul_mono_right a h

noncomputable def close (x : Tuple) := mul x top

theorem expands (x : Tuple) : le x (close x) := by
  have h := mul_mono_left x (greatest pureUnit)
  rw [mul_unit,mul_comm top] at h
  exact h

@[simp] theorem close_top : close top = top := Complete.antisymm (greatest _) (expands _)

theorem close_closed (x : Tuple) : close (close x) = close x := by
  unfold close
  rw [mul_assoc,show mul top top = top from close_top]

theorem close_mono {x y : Tuple} (h : le x y) : le (close x) (close y) := mul_mono_left _ h

theorem close_mul (x y : Tuple) : mul (close x) (close y) = close (mul x y) := by
  unfold close
  rw [mul_assoc x top,← mul_assoc top y,mul_comm top y,mul_assoc y top,show mul top top = top from close_top,mul_assoc]

abbrev Fixed := {x : Tuple // close x = x}
noncomputable def generate (x : Tuple) : Fixed := ⟨close x,close_closed x⟩
noncomputable def pure (i : Grade) (x : Data i) : Fixed := generate (pureAt i x)

instance : Complete Fixed where
  le a b := le a.val b.val
  refl _ := Complete.refl _
  trans := Complete.trans
  antisymm h k := Subtype.ext (Complete.antisymm h k)
  sup f := ⟨sup (fun i => (f i).val),(sup_mul _ top).trans (congrArg sup (funext fun i => (f i).property))⟩
  inf f := ⟨inf (fun i => (f i).val),by
    apply Complete.antisymm _ (expands _)
    apply (Complete.glb ..).mpr; intro i
    have h := close_mono (inf_below (fun i => (f i).val) i)
    rwa [(f i).property] at h⟩
  lub f a := Complete.lub (fun i => (f i).val) a.val
  glb f a := Complete.glb (fun i => (f i).val) a.val

theorem fixed_meet (a b : Fixed) : (meet a b).val = meet a.val b.val :=
  congrArg inf (funext fun i => by cases i <;> rfl)
theorem fixed_join (a b : Fixed) : (join a b).val = join a.val b.val :=
  congrArg sup (funext fun i => by cases i <;> rfl)

instance : Distributed Fixed where
  meet_sup a f := Subtype.ext ((fixed_meet ..).trans ((Distributed.meet_sup a.val _).trans
    (congrArg sup (funext fun i => (fixed_meet a (f i)).symm))))
  join_inf a f := Subtype.ext ((fixed_join ..).trans ((Distributed.join_inf a.val _).trans
    (congrArg inf (funext fun i => (fixed_join a (f i)).symm))))

noncomputable def times (x y : Fixed) : Fixed := ⟨mul x.val y.val,by
  rw [← close_mul,x.property,y.property]⟩

theorem times_comm (x y : Fixed) : times x y = times y x := Subtype.ext (mul_comm ..)
theorem times_unit (x : Fixed) : times top x = x := by
  apply Subtype.ext
  have h : (top : Fixed).val = top := congrArg inf (funext (fun i : Empty => i.elim))
  change mul (top : Fixed).val x.val = _
  rw [h,mul_comm]; exact x.property

noncomputable def residual (x y : Fixed) := sup (fun t : {t : Fixed // le (times x t) y} => t.val)

theorem times_sup (x : Fixed) (f : I → Fixed) : times x (sup f) = sup (fun i => times x (f i)) :=
  Subtype.ext (mul_right x.val (fun i => (f i).val))

theorem adjunction (x y z : Fixed) : le (times x y) z ↔ le y (residual x z) := by
  constructor
  · intro h; exact below_sup (fun t : {t : Fixed // le (times x t) z} => t.val) ⟨y,h⟩
  · intro h
    have bound : le (times x (residual x z)) z := by
      unfold residual
      rw [times_sup]; exact (Complete.lub ..).mpr fun i => i.property
    exact Complete.trans (mul_mono_right x.val h) bound

noncomputable def algebra : PositiveAlgebra Fixed where
  zero := bot
  one := top
  tensor := times
  arrow := residual
  le := Bounds.le
  refl := Complete.refl
  trans := Complete.trans
  antisymm := Complete.antisymm
  least := Bounds.least
  greatest := Bounds.greatest
  comm := times_comm
  unit := times_unit
  assoc x y z := Subtype.ext (mul_assoc x.val y.val z.val)
  mono := by
    intro a b c d h k
    change le (mul a.val c.val) (mul b.val d.val)
    exact Complete.trans (mul_mono_left c.val h) (mul_mono_right b.val k)
  resid := adjunction ..
  meet := Bounds.meet
  join := Bounds.join
  infimum := Bounds.inf
  supremum := Bounds.sup
  glb := le_meet ..
  lub := le_join ..
  countableGlb := Complete.glb ..
  countableLub := Complete.lub ..

theorem distributions : DistributiveBounds algebra.toValueOps algebra.le :=
  ⟨fun {f a} => Complete.lub f a,fun {f a} => Complete.glb f a,fun a f => Distributed.meet_sup a f,fun a f => Distributed.join_inf a f⟩

theorem generate_sup (f : I → Tuple) : generate (sup f) = sup (fun i => generate (f i)) :=
  Subtype.ext (sup_mul f top)

theorem generate_mul (x y : Tuple) : times (generate x) (generate y) = generate (mul x y) :=
  Subtype.ext (close_mul x y)

theorem generator_product (i j : Grade) (a : Data i) (b : Data j) :
    times (pure i a) (pure j b) = generate (kernel i j a b) :=
  (generate_mul ..).trans (congrArg generate (mul_pure ..))

end CK.Counter
