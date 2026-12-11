import Std

namespace CK.Coefficients

/-- Multiplicities let us exchange occurrences freely and cancel just the
occurrence being cut. We use the same notation for finite proof forests. -/
structure Bag (α : Type) where
  count : α → Nat

namespace Bag
variable {α : Type} {a b : α} {s t : Bag α}

instance : Zero (Bag α) := ⟨⟨fun _ => 0⟩⟩
instance : Add (Bag α) := ⟨fun x y => ⟨fun a => x.count a + y.count a⟩⟩
noncomputable def single (a : α) : Bag α := by
  classical
  exact ⟨fun b => if a = b then 1 else 0⟩

theorem ext (h : ∀ a, s.count a = t.count a) : s = t := by
  cases s; cases t; exact congrArg Bag.mk (funext h)

instance : Std.Associative (α := Bag α) (· + ·) := ⟨fun _ _ _ => ext fun _ => Nat.add_assoc ..⟩
instance : Std.Commutative (α := Bag α) (· + ·) := ⟨fun _ _ => ext fun _ => Nat.add_comm ..⟩
@[simp] theorem zero_add (s : Bag α) : 0 + s = s := ext fun _ => Nat.zero_add _
@[simp] theorem add_zero (s : Bag α) : s + 0 = s := rfl

theorem swap (s t : Bag α) : s + t = t + s := by ac_rfl
theorem assoc (s t u : Bag α) : (s + t) + u = s + (t + u) := by ac_rfl

@[simp] theorem count_add (s t : Bag α) (a : α) : (s + t).count a = s.count a + t.count a := rfl
@[simp] theorem count_single (a : α) : (single a).count a = 1 := by classical simp [single]

theorem cancel {r : Bag α} (h : r + s = r + t) : s = t :=
  ext fun a => Nat.add_left_cancel (congrArg (fun x => x.count a) h)

theorem extract (h : 0 < s.count a) : ∃ r, s = single a + r := by
  classical
  refine ⟨⟨fun x => s.count x - (single a).count x⟩,ext fun x => ?_⟩
  by_cases eq : a = x
  · subst x; simp only [count_add, count_single]; omega
  · simp [single,eq]

theorem split {r : Bag α} (h : single a + r = s + t) :
    (∃ x, s = single a + x ∧ r = x + t) ∨ (∃ x, t = single a + x ∧ r = s + x) := by
  have eq := congrArg (fun z => z.count a) h
  simp only [count_add,count_single] at eq
  rcases (show 0 < s.count a ∨ 0 < t.count a by omega) with hs | ht
  · obtain ⟨x,rfl⟩ := extract hs
    exact .inl ⟨x,rfl,cancel (h.trans (assoc ..))⟩
  · obtain ⟨x,rfl⟩ := extract ht
    exact .inr ⟨x,rfl,cancel (h.trans (by ac_rfl))⟩

theorem focus (h : single a + s = single b + t) :
    (a = b ∧ s = t) ∨ (∃ x, t = single a + x ∧ s = single b + x) := by
  classical
  by_cases eq : a = b
  · subst b; exact .inl ⟨rfl,cancel h⟩
  rcases split h with ⟨x,hx,_⟩ | oth
  · have := congrArg (fun z => z.count a) hx
    simp [single,Ne.symm eq] at this; omega
  · exact .inr oth

end Bag

/-- A cut-free proof can have unbounded finite branches. Record its branching
shape instead of assigning it a natural-number height. -/
inductive Rank (K : Type) where
  | leaf
  | fork (left right : Rank K)
  | choose (branches : K → Rank K)

abbrev Budget (K : Type) := Bag (Rank K)
open Bag

/-- Expose the premises of one inference in a forest. -/
inductive Children : Rank K → Budget K → Prop where
  | fork (a b : Rank K) : Children (.fork a b) (single a + single b)
  | choose (f : K → Rank K) (i : K) : Children (.choose f) (single (f i))

inductive Step : Budget K → Budget K → Prop where
  | expose {a : Rank K} {s : Budget K} (h : Children a s) (rest : Budget K) :
      Step (s + rest) (single a + rest)

namespace Step
variable {p q : Budget K}

theorem add (h : Step p q) (r : Budget K) : Step (p + r) (q + r) := by
  cases h with
  | expose h s => rw [assoc,assoc]; exact .expose h (s + r)

theorem add_left (h : Step p q) (r : Budget K) : Step (r + p) (r + q) := by
  rw [swap r,swap r]; exact h.add _

/-- A step in the combined forest advances one of its two parts.
Nested induction therefore proves termination of the combined process. -/
theorem acc_add (hp : Acc Step p) (hq : Acc Step q) : Acc Step (p + q) := by
  induction hp generalizing q with
  | intro p _ ih =>
    induction hq with
    | intro q hq iq =>
      apply Acc.intro
      intro u h
      generalize eq : p + q = v at h
      cases h with
      | @expose a s sub r =>
        rcases Bag.split eq.symm with ⟨x,eq',rfl⟩ | ⟨x,eq',rfl⟩
        · rw [← assoc]; exact ih _ (eq' ▸ Step.expose sub x) (.intro _ hq)
        · rw [show s + (p + x) = p + (s + x) by ac_rfl]
          exact iq _ (eq' ▸ Step.expose sub x)

theorem acc (r : Rank K) : Acc Step (single r) := by
  suffices ∀ t : Rank K, (∀ s, Children t s → Acc Step s) → Acc Step (single t) by
    induction r with
    | leaf => exact this _ (by intro s h; cases h)
    | fork a b ha hb => exact this _ (by intro s h; cases h; exact acc_add ha hb)
    | choose f ih => exact this _ (by intro s h; cases h; apply ih)
  intro t ih
  apply Acc.intro
  intro s h
  generalize eq : single t = v at h
  cases h with
  | @expose a u sub x =>
    rcases Bag.focus (s := 0) eq with ⟨rfl,hx⟩ | ⟨y,_,bad⟩
    · rw [← hx,add_zero]; exact ih _ sub
    · have e := congrArg (fun z => z.count a) bad
      simp only [count_add,count_single] at e
      change 0 = 1 + _ at e; omega

end Step
end CK.Coefficients
