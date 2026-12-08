import TransparentTruthForCK.TableEquations

namespace CK.Dyadic

/-- All distances below are measured in units of the current dyadic grid. -/
def Near (a b e : Nat) := a ≤ b+e ∧ b ≤ a+e
theorem near_refl (a : Nat) : Near a a 0 := ⟨Nat.le_refl _,Nat.le_refl _⟩
theorem near_symm {a b e} (h : Near a b e) : Near b a e := And.symm h
theorem near_trans {a b c e f} (h : Near a b e) (k : Near b c f) : Near a c (e+f) := by
  obtain ⟨_,_⟩ := h; obtain ⟨_,_⟩ := k; constructor <;> omega

def scale : Nat → Nat | 0 => 1 | n+1 => 2*scale n
theorem scale_pos (n : Nat) : 0 < scale n := by induction n <;> simp_all [scale]
theorem le_scale (n : Nat) : n < scale n := by
  induction n with
  | zero => decide
  | succ n ih => rw [scale]; omega

def product (m a b : Nat) := a+b-m
def residual (m a b : Nat) := min m (m-a+b)

theorem product_near {a a' b b' e f : Nat} (m : Nat) (h : Near a a' e) (k : Near b b' f) :
    Near (product m a b) (product m a' b') (e+f) := by
  obtain ⟨_,_⟩ := h; obtain ⟨_,_⟩ := k; unfold product Near; omega
theorem residual_near {a a' b b' e f : Nat} (m : Nat) (h : Near a a' e) (k : Near b b' f) :
    Near (residual m a b) (residual m a' b') (e+f) := by
  obtain ⟨_,_⟩ := h; obtain ⟨_,_⟩ := k; unfold residual Near; omega
theorem product_double (m a b : Nat) : product (2*m) (2*a) (2*b) = 2*product m a b := by unfold product; omega
theorem residual_double (m a b : Nat) : residual (2*m) (2*a) (2*b) = 2*residual m a b := by unfold residual; omega

/-- An interval point has bounded error on doubling to the next grid. Sequences
at uniformly bounded grid distance represent the same point. -/
structure Approx where
  atLevel : Nat → Nat
  capped : ∀ n, atLevel n ≤ scale n
  regular : ∃ e, ∀ n, Near (atLevel (n+1)) (2*atLevel n) e

namespace Approx
def le (a b : Approx) := ∃ e, ∀ n, a.atLevel n ≤ b.atLevel n + e
theorem refl (a : Approx) : le a a := ⟨0,fun _ => Nat.le_refl _⟩
theorem trans {a b c : Approx} (h : le a b) (k : le b c) : le a c := by
  obtain ⟨e,h⟩ := h; obtain ⟨f,k⟩ := k
  exact ⟨e+f,fun n => by have := h n; have := k n; omega⟩

def zero : Approx := ⟨fun _ => 0,fun _ => Nat.zero_le _,0,fun _ => near_refl 0⟩
def one : Approx := ⟨scale,fun _ => Nat.le_refl _,0,fun _ => near_refl _⟩

def mul (a b : Approx) : Approx where
  atLevel n := product (scale n) (a.atLevel n) (b.atLevel n)
  capped n := by have := a.capped n; have := b.capped n; unfold product; omega
  regular := by
    obtain ⟨e,h⟩ := a.regular; obtain ⟨f,k⟩ := b.regular
    exact ⟨e+f,fun n => by rw [← product_double]; exact product_near _ (h n) (k n)⟩

def imp (a b : Approx) : Approx where
  atLevel n := residual (scale n) (a.atLevel n) (b.atLevel n)
  capped _ := Nat.min_le_left _ _
  regular := by
    obtain ⟨e,h⟩ := a.regular; obtain ⟨f,k⟩ := b.regular
    exact ⟨e+f,fun n => by rw [← residual_double]; exact residual_near _ (h n) (k n)⟩

theorem eqv {a b : Approx} (h : ∃ e, ∀ n, Near (a.atLevel n) (b.atLevel n) e) : le a b ∧ le b a := by
  obtain ⟨e,h⟩ := h; exact ⟨⟨e,fun n => (h n).1⟩,e,fun n => (h n).2⟩
theorem near_of_equiv {a b : Approx} (h : le a b ∧ le b a) : ∃ e, ∀ n, Near (a.atLevel n) (b.atLevel n) e := by
  obtain ⟨⟨e,f⟩,k,g⟩ := h
  exact ⟨e+k,fun n => by have := f n; have := g n; unfold Near; omega⟩

def setoid : Setoid Approx where
  r a b := le a b ∧ le b a
  iseqv := ⟨fun x => ⟨refl x,refl x⟩,fun h => And.symm h,fun h k => ⟨trans h.1 k.1,trans k.2 h.2⟩⟩

theorem mul_congr {a a' b b' : Approx} (ac : setoid.r a a') (bc : setoid.r b b') :
    setoid.r (a.mul b) (a'.mul b') := by
  obtain ⟨e,h⟩ := near_of_equiv ac; obtain ⟨f,k⟩ := near_of_equiv bc
  exact eqv ⟨e+f,fun n => product_near _ (h n) (k n)⟩
theorem imp_congr {a a' b b' : Approx} (ac : setoid.r a a') (bc : setoid.r b b') :
    setoid.r (a.imp b) (a'.imp b') := by
  obtain ⟨e,h⟩ := near_of_equiv ac; obtain ⟨f,k⟩ := near_of_equiv bc
  exact eqv ⟨e+f,fun n => residual_near _ (h n) (k n)⟩

end Approx

abbrev Interval := Quotient Approx.setoid
def point (a : Approx) : Interval := Quotient.mk _ a
noncomputable def sample (x : Interval) : Approx := (Quotient.exists_rep x).choose
@[simp] theorem point_sample (x : Interval) : point (sample x) = x := (Quotient.exists_rep x).choose_spec

private theorem point_equal {a b : Approx} (h : ∀ n, a.atLevel n = b.atLevel n) : point a = point b :=
  Quotient.sound (s := Approx.setoid) (Approx.eqv ⟨0,fun n => by rw [h n]; exact near_refl _⟩)

def order (x y : Interval) := Quotient.liftOn₂ x y Approx.le fun _ _ _ _ h k => propext
  ⟨fun l => Approx.trans h.2 (Approx.trans l k.1),fun l => Approx.trans h.1 (Approx.trans l k.2)⟩
def times (x y : Interval) := Quotient.liftOn₂ x y (fun a b => point (a.mul b))
  fun _ _ _ _ h k => Quotient.sound (s := Approx.setoid) (Approx.mul_congr h k)
def implies (x y : Interval) := Quotient.liftOn₂ x y (fun a b => point (a.imp b))
  fun _ _ _ _ h k => Quotient.sound (s := Approx.setoid) (Approx.imp_congr h k)

def scalars : Coefficients.Scalars Interval where
  zero := point Approx.zero
  one := point Approx.one
  le := order
  mul := times
  imp := implies
  refl := by rintro ⟨a⟩; exact Approx.refl a
  trans := by rintro ⟨a⟩ ⟨b⟩ ⟨c⟩; exact Approx.trans
  least := by rintro ⟨a⟩; exact ⟨0,fun _ => Nat.zero_le _⟩
  greatest := by rintro ⟨a⟩; exact ⟨0,a.capped⟩
  unit := by rintro ⟨a⟩; apply point_equal; intro n; change product (scale n) (scale n) _ = _
             unfold product; omega
  comm := by rintro ⟨a⟩ ⟨b⟩; apply point_equal; intro n
             change product (scale n) _ _ = product _ _ _; unfold product; omega
  assoc := by rintro ⟨a⟩ ⟨b⟩ ⟨c⟩; apply point_equal; intro n
              change product _ (product _ _ _) _ = product _ _ (product _ _ _)
              have := a.capped n; have := b.capped n; have := c.capped n
              unfold product; omega
  mono := by
    rintro ⟨a⟩ ⟨b⟩ ⟨c⟩ ⟨d⟩ ⟨e,h⟩ ⟨f,k⟩
    refine ⟨e+f,fun n => ?_⟩
    change product _ _ _ ≤ product _ _ _ + _; have := h n; have := k n; unfold product; omega
  resid := by
    rintro ⟨a⟩ ⟨b⟩ ⟨c⟩
    constructor <;> rintro ⟨e,h⟩ <;> refine ⟨e,fun n => ?_⟩
    · have h' : product (scale n) (a.atLevel n) (b.atLevel n) ≤ c.atLevel n + e := h n
      change b.atLevel n ≤ residual _ _ _ + e
      have := a.capped n; have := b.capped n; unfold residual; unfold product at h'; omega
    · have h' : b.atLevel n ≤ residual (scale n) (a.atLevel n) (c.atLevel n) + e := h n
      change product _ _ _ ≤ c.atLevel n + e
      have := a.capped n; unfold product; unfold residual at h'; omega

theorem neg_involutive (x : Interval) :
    scalars.imp (scalars.imp x scalars.zero) scalars.zero = x := by
  induction x using Quotient.ind with
  | _ a =>
    apply point_equal
    intro n
    have := a.capped n
    change residual (scale n) (residual (scale n) (a.atLevel n) 0) 0 = a.atLevel n
    unfold residual
    omega

theorem nontrivial : ¬ scalars.le scalars.one scalars.zero := by
  rintro ⟨e,h⟩
  have bad : scale e ≤ 0+e := h e
  have := le_scale e; omega

end CK.Dyadic
