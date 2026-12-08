import TransparentTruthForCK.GradedProduct
import TransparentTruthForCK.CantorAlgebra

namespace CK.Counter
open Bounds Cantor

inductive Grade where
  | unit | a | b | c | ab | ac | bc | abc
  deriving DecidableEq

def Data : Grade → Type
  | .unit | .c | .abc => Prop
  | .a | .b | .bc => Open
  | .ab => Open × Prop
  | .ac => Nat → Open

instance (i : Grade) : Complete (Data i) := by cases i <;> unfold Data <;> infer_instance
abbrev Tuple := (i : Grade) → Data i

noncomputable def guard [Complete A] (p : Prop) (x : A) := @ite _ p (Classical.propDecidable _) x bot
@[simp] theorem guard_yes [Complete A] (x : A) : guard True x = x := if_pos trivial
@[simp] theorem guard_no [Complete A] (x : A) : guard False x = bot := if_neg id
theorem guard_preserves [Complete A] (p : Prop) : Preserves (guard (A := A) p) := by
  intro I f; by_cases h : p <;> simp [guard,h,sup_bot]
theorem guard_prop [Complete A] (a : A) : Preserves (fun p : Prop => guard p a) := by
  intro I f
  change guard (∃ i, f i) a = _
  by_cases h : ∃ i, f i
  · rw [guard,if_pos h]
    obtain ⟨i,hi⟩ := h
    apply Complete.antisymm
    · have l := below_sup (fun i => guard (f i) a) i
      rwa [guard,if_pos hi] at l
    · apply (Complete.lub ..).mpr; intro j
      by_cases yes : f j <;> simp only [guard,if_pos,if_neg,yes] <;> first | apply least | apply Complete.refl
  · rw [guard,if_neg h]
    have none i : ¬ f i := fun hi => h ⟨i,hi⟩
    simp only [guard,if_neg (none _),sup_bot]

def different (x : Nat → Open) (v : Open) :=
  ∃ n i, occupied (meet (x n) (cylinder n i)) ∧ occupied (meet v (cylinder n (!i)))

theorem occupied_meet_sup (f : I → Open) (v : Open) :
    occupied (meet (sup f) v) ↔ ∃ i, occupied (meet (f i) v) := by
  rw [meet_comm,Distributed.meet_sup,occupied_sup]
  exact exists_congr fun i => by rw [meet_comm]

theorem different_left (v : Open) : Preserves (fun x => different x v) := by
  intro I f
  apply propext
  change (∃ n i, occupied (meet (sup (fun j => f j n)) _) ∧ _) ↔ ∃ j, different (f j) v
  simp only [occupied_meet_sup]
  exact ⟨fun ⟨n,i,⟨j,h⟩,k⟩ => ⟨j,n,i,h,k⟩,fun ⟨j,n,i,h,k⟩ => ⟨n,i,⟨j,h⟩,k⟩⟩

theorem different_right (x : Nat → Open) : Preserves (different x) := by
  intro I f
  apply propext
  change (∃ n i, _ ∧ occupied (meet (sup f) _)) ↔ ∃ j, different x (f j)
  simp only [occupied_meet_sup]
  exact ⟨fun ⟨n,i,h,j,k⟩ => ⟨j,n,i,h,k⟩,fun ⟨j,n,i,h,k⟩ => ⟨n,i,h,j,k⟩⟩

theorem different_const (u v : Open) : different (fun _ => u) v = (occupied u ∧ occupied v) :=
  propext ⟨fun ⟨_,_,⟨s,h⟩,t,k⟩ => ⟨⟨s,((holds_meet ..).mp h).1⟩,t,((holds_meet ..).mp k).1⟩,
    fun ⟨hu,hv⟩ => mismatch _ _ hu hv⟩

noncomputable def pureAt (i : Grade) (x : Data i) : Tuple := single i x

private theorem put_map {A : Type} [Complete A] {i : Grade} {f : A → Data i} (h : Preserves f) :
    Preserves (fun x => pureAt i (f x)) := Preserves.comp (single_preserves i) h

private theorem keep {A : Type} [Complete A] {B : Type} [Complete B] (p : Prop) {f : A → B}
    (h : Preserves f) : Preserves (fun x => guard p (f x)) := Preserves.comp (guard_preserves p) h

private theorem constant_zero [Complete A] [Complete B] : Preserves (fun _ : A => (bot : B)) :=
  fun _ => sup_bot.symm

private theorem and_map {A : Type} [Complete A] (p : Prop) {q : A → Prop} (hq : Preserves q) :
    Preserves (fun a => p ∧ q a) := by
  intro I f; change (p ∧ q (sup f)) = (∃ i, p ∧ q (f i))
  rw [hq f]
  exact propext ⟨fun ⟨h,i,hi⟩ => ⟨i,h,hi⟩,fun ⟨i,h,hi⟩ => ⟨h,i,hi⟩⟩

private theorem occ_map : Preserves occupied := fun f => propext (occupied_sup f)

private theorem pair_map (u : Open) : Preserves (fun v => (meet u v,occupied u ∧ occupied v)) := by
  intro I f
  exact Prod.ext (Distributed.meet_sup u f) (and_map (occupied u) occ_map f)

private theorem swapped_map (v : Open) : Preserves (fun u => (meet u v,occupied u ∧ occupied v)) := by
  intro I f
  apply Prod.ext
  · change meet (sup f) v = sup (fun i => meet (f i) v)
    rw [meet_comm,Distributed.meet_sup]
    exact congrArg sup (funext fun i => meet_comm ..)
  · change (occupied (sup f) ∧ occupied v) = (∃ i, occupied (f i) ∧ occupied v)
    rw [occupied_sup]; exact propext ⟨fun ⟨⟨i,h⟩,k⟩ => ⟨i,h,k⟩,fun ⟨i,h,k⟩ => ⟨⟨i,h⟩,k⟩⟩

private theorem ab_map : Preserves (fun x : Open × Prop => occupied x.1 ∨ x.2) := by
  intro I f
  change (occupied (sup (fun i => (f i).1)) ∨ (∃ i, (f i).2)) = (∃ i, occupied (f i).1 ∨ (f i).2)
  rw [occupied_sup]
  exact propext ⟨fun h => h.elim (fun ⟨i,h⟩ => ⟨i,Or.inl h⟩) (fun ⟨i,h⟩ => ⟨i,Or.inr h⟩),
    fun ⟨i,h⟩ => h.elim (fun h => Or.inl ⟨i,h⟩) (fun h => Or.inr ⟨i,h⟩)⟩

/-- Homogeneous multiplication. The order of a,b in the ab coordinate matters
only for identifying the two predicate families. -/
noncomputable def kernel : (i j : Grade) → Data i → Data j → Tuple
  | .unit,j,p,y => guard p (pureAt j y)
  | i,.unit,x,p => guard p (pureAt i x)
  | .a,.b,u,v | .b,.a,v,u => pureAt .ab (meet u v,occupied u ∧ occupied v)
  | .a,.c,u,s | .c,.a,s,u => guard s (pureAt .ac (fun _ => u))
  | .b,.c,v,s | .c,.b,s,v => guard s (pureAt .bc v)
  | .ab,.c,k,s | .c,.ab,s,k => guard s (pureAt .abc (occupied k.1 ∨ k.2))
  | .a,.bc,u,v | .bc,.a,v,u => pureAt .abc (occupied u ∧ occupied v)
  | .ac,.b,x,v | .b,.ac,v,x => pureAt .abc (different x v)
  | _,_,_,_ => bot

theorem pure_false (i : Grade) : pureAt i (bot : Data i) = bot := preserve_bot (single_preserves i)
private theorem unit_unit (x y : Prop) : guard x (pureAt .unit y) = guard y (pureAt .unit x) := by
  by_cases hx : x <;> by_cases hy : y <;> simp [guard,hx,hy]
  all_goals have eq : (False : Prop) = (bot : Data .unit) := propext ⟨False.elim,fun ⟨i,_⟩ => i.elim⟩
  all_goals rw [eq,pure_false]

theorem kernel_comm (i j : Grade) (x : Data i) (y : Data j) : kernel i j x y = kernel j i y x := by
  cases i <;> cases j <;> first | rfl | exact unit_unit _ _

theorem kernel_preserves (i j : Grade) (x : Data i) : Preserves (kernel i j x) := by
  cases i <;> cases j
  all_goals try exact keep _ (single_preserves _)
  all_goals try exact guard_prop _
  all_goals try exact constant_zero
  case a.b => exact put_map (i := .ab) (f := fun v : Open => (meet x v,occupied x ∧ occupied v)) (pair_map x)
  case b.a => exact put_map (i := .ab) (f := fun u : Open => (meet u x,occupied u ∧ occupied x)) (swapped_map x)
  case c.a => exact keep (f := fun u : Open => pureAt .ac (fun _ => u)) x (put_map (i := .ac) (f := fun a : Open => fun _ : Nat => a) (fun _ => rfl))
  case c.b => exact keep (f := pureAt .bc) x (single_preserves (T := Data) Grade.bc)
  case c.ab => exact keep (f := fun u : Open × Prop => pureAt .abc (occupied u.1 ∨ u.2)) x (put_map (i := .abc) (f := fun u : Open × Prop => occupied u.1 ∨ u.2) ab_map)
  case a.bc => exact put_map (i := .abc) (f := fun v : Open => occupied x ∧ occupied v) (and_map (q := occupied) (occupied x) occ_map)
  case b.ac => exact put_map (i := .abc) (f := fun u => different u x) (different_left x)
  case ac.b => exact put_map (i := .abc) (f := different x) (different_right x)
  case bc.a =>
    apply put_map (i := .abc) (f := fun u : Open => occupied u ∧ occupied x)
    intro I f
    change (occupied (sup f) ∧ occupied x) = (∃ i, occupied (f i) ∧ occupied x)
    rw [occupied_sup]
    exact propext ⟨fun ⟨⟨i,h⟩,k⟩ => ⟨i,h,k⟩,fun ⟨i,h,k⟩ => ⟨⟨i,h⟩,k⟩⟩

end CK.Counter
