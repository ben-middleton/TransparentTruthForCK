import TransparentTruthForCK.CounterCoordinates

namespace CK.Counter
open Bounds Cantor

noncomputable def atomA (n : Nat) (i : Bool) := pure .a (cylinder n i)
noncomputable def atomB (n : Nat) (i : Bool) := pure .b (cylinder n i)
noncomputable def atomC := pure .c True
def spike (n k : Nat) : Open := if k = n then top else bot
noncomputable def atomE (n : Nat) := pure .ac (spike n)

@[simp] theorem cover_a (n : Nat) : join (atomA n false) (atomA n true) = pure .a top :=
  (pure_join ..).trans (congrArg (pure .a) (cylinders_cover n))
@[simp] theorem cover_b (n : Nat) : join (atomB n false) (atomB n true) = pure .b top :=
  (pure_join ..).trans (congrArg (pure .b) (cylinders_cover n))

theorem spikes_cover : sup spike = fun _ => (top : Open) := by
  funext k
  apply Complete.antisymm (greatest _)
  have h := below_sup (fun i => spike i k) k
  simpa only [spike,if_pos rfl] using h

theorem ac_cover : times (pure .a top) atomC = sup atomE := by
  rw [show sup atomE = pure .ac (sup spike) from (pure_preserves .ac spike).symm,spikes_cover]
  exact (generator_product ..).trans (congrArg generate (guard_yes _))

noncomputable def leftValue := times (pure .a top) (pure .b top)
noncomputable def cross (n : Nat) (i : Bool) := times (atomA n i) (atomB n (!i))
noncomputable def matched (n : Nat) (i : Bool) := times (meet (atomE n) (atomA n i)) (atomB n i)
noncomputable def crossJoin := sup (fun n => join (cross n false) (cross n true))

def abFirst (x : Fixed) : Open := (x.val .ab).1
theorem ab_join (x y : Fixed) : abFirst (join x y) = join (abFirst x) (abFirst y) := by
  unfold abFirst
  rw [fixed_join,join_app]
  exact congrArg sup (funext fun i => by cases i <;> rfl)
theorem ab_sup (f : I → Fixed) : abFirst (sup f) = sup (fun i => abFirst (f i)) := rfl

theorem left_positive : abFirst leftValue = top := by
  unfold leftValue; rw [generator_product]
  change ((pure .ab _).val .ab).1 = _
  rw [ab_coordinate]; exact meet_top _
theorem cross_zero (n : Nat) (i : Bool) : abFirst (cross n i) = bot := by
  unfold cross atomA atomB; rw [generator_product]
  change ((pure .ab _).val .ab).1 = _
  rw [ab_coordinate]; exact opposite_zero .. 

theorem crossJoin_zero : abFirst crossJoin = bot := by
  unfold crossJoin
  simp only [ab_sup,ab_join,cross_zero,join_bot,sup_bot]

private theorem matched_different (n : Nat) (i : Bool) (x : Nat → Open)
    (sp : le x (spike n)) (bit : ∀ k, le (x k) (cylinder n i)) :
    ¬ different x (cylinder n i) := by
  rintro ⟨k,j,⟨s,hs⟩,t,ht⟩
  obtain ⟨xs,cj⟩ := (holds_meet ..).mp hs
  obtain ⟨ci,opp⟩ := (holds_meet ..).mp ht
  by_cases eq : k = n
  · subst k
    have atS := bit n s xs
    have same := atS.2.symm.trans cj.2
    have other := ci.2.symm.trans opp.2
    cases i <;> cases j <;> contradiction
  · have empty := sp k s xs
    simp only [spike,if_neg eq] at empty
    exact not_occupied_bot ⟨s,empty⟩

theorem matched_zero (n : Nat) (i : Bool) : matched n i = bot := by
  let x := meet (atomE n) (atomA n i)
  apply (annihilate_b x (cylinder n i)).mpr
  rw [right_pure]
  apply Complete.antisymm _ (least _)
  apply (Complete.lub ..).mpr
  intro j
  have only (j : Grade) (h : j ≠ .ac) (k : j ≠ .abc) : x.val j = bot := by
    apply Complete.antisymm _ (least _)
    have l := (meet_left (atomE n) (atomA n i) : le x (atomE n)) j
    rwa [show (atomE n).val j = bot from ac_support _ _ h k] at l
  cases j <;> first
    | rw [only _ (by decide) (by decide),kernel_left_zero]; exact Complete.refl _
    | exact (Complete.refl (bot : Tuple))
    | skip
  case ac =>
    have sp := (meet_left (atomE n) (atomA n i) : le x (atomE n)) Grade.ac
    change le (x.val .ac) ((pure .ac (spike n)).val .ac) at sp
    rw [ac_coordinate] at sp
    have bit := Complete.trans ((meet_right (atomE n) (atomA n i) : le x (atomA n i)) Grade.ac) (a_ac (cylinder n i))
    have no := matched_different n i (x.val .ac) sp bit
    change le (pureAt .abc (different _ _)) bot
    rw [propext (iff_false_intro no),← prop_bot]
    exact (pure_false .abc) ▸ Complete.refl _

/-- The positive ab coordinate of the antecedent is absent from both disjuncts. -/
theorem separates {r : Fixed} (h : le (times r atomC) bot) :
    ¬ le leftValue (join crossJoin r) := by
  intro cmp
  have below : le (abFirst leftValue) (abFirst (join crossJoin r)) := (cmp Grade.ab).1
  rw [left_positive,ab_join,crossJoin_zero,show abFirst r = bot from empty_ab h,join_bot] at below
  obtain ⟨s,hs⟩ := occupied_top
  exact not_occupied_bot ⟨s,below s hs⟩

end CK.Counter
