import TransparentTruthForCK.CoefficientMoves

namespace CK.Coefficients

/-- Scalar operations used at an individual table entry. -/
structure Scalars (S : Type) where
  zero : S
  one : S
  le : S → S → Prop
  mul : S → S → S
  imp : S → S → S
  refl : ∀ x, le x x
  trans : ∀ {x y z}, le x y → le y z → le x z
  least : ∀ x, le zero x
  greatest : ∀ x, le x one
  unit : ∀ x, mul one x = x
  comm : ∀ x y, mul x y = mul y x
  assoc : ∀ x y z, mul (mul x y) z = mul x (mul y z)
  mono : ∀ {a b c d}, le a b → le c d → le (mul a c) (mul b d)
  resid : ∀ {a b c}, le (mul a b) c ↔ le b (imp a c)

abbrev Table (K S : Type) := Move K → Move K → S

structure Comparison (V : Scalars S) (A B : Table K S) where
  challenge : Move K → Move K → Move K
  answer : Move K → Move K → Move K
  challenge_mono : Move.Mono₂ challenge
  answer_mono : Move.Mono₂ answer
  valid : ∀ a y, V.le (A a (challenge a y)) (B (answer a y) y)

def Below (V : Scalars S) (A B : Table K S) := Nonempty (Comparison V A B)

namespace Move
theorem first_mono : Mono₂ (fun x _ : Move K => x) := fun h _ => h
theorem second_mono : Mono₂ (fun _ y : Move K => y) := fun _ h => h
theorem const_mono (a : Move K) : Mono₂ (fun _ _ => a) := fun _ _ => sub_refl a
theorem combine {f g h : Move K → Move K → Move K} (fmon : Mono₂ f) (gmon : Mono₂ g)
    (hmon : Mono₂ h) : Mono₂ (fun a y => f (g a y) (h a y)) := fun ac bd => fmon (gmon ac bd) (hmon ac bd)
theorem projection {f : Move K → Move K → Move K} (p : Site K → Site K) (m : Mono₂ f) :
    Mono₂ (fun a y => project p (f a y)) := fun ac bd => project_mono p (m ac bd)
end Move

namespace Comparison
variable {V : Scalars S} {A B C : Table K S}
open Move

def id (V : Scalars S) (A : Table K S) : Comparison V A A :=
  ⟨fun _ y => y,fun a _ => a,second_mono,first_mono,fun _ _ => V.refl _⟩

/-- Feedback identifies the two intermediate occurrences of the middle table. -/
def comp (p : Comparison V A B) (q : Comparison V B C) : Comparison V A C := by
  let f (a z y : Move K) := q.challenge (p.answer a y) z
  have mono (a z) : Mono (f a z) := fun sub => q.challenge_mono (p.answer_mono (sub_refl _) sub) (sub_refl _)
  let mid a z := feedback (f a z) (mono a z)
  have midMono : Mono₂ mid := fun ac bd => feedback_mono _ _ (fun _ =>
    q.challenge_mono (p.answer_mono ac (sub_refl _)) bd)
  refine ⟨_,_,combine p.challenge_mono first_mono midMono,
    combine q.answer_mono (combine p.answer_mono first_mono midMono) second_mono,?_⟩
  intro a z
  apply V.trans (p.valid a (mid a z))
  have eq : mid a z = q.challenge (p.answer a (mid a z)) z := feedback_eq _ _
  have step := q.valid (p.answer a (mid a z)) z
  rwa [← eq] at step

end Comparison

namespace Table
open Move
variable (V : Scalars S)
theorem refl (A : Table K S) : Below V A A := ⟨Comparison.id V A⟩
theorem trans {A B C : Table K S} (ab : Below V A B) (bc : Below V B C) : Below V A C :=
  ab.elim fun p => bc.elim fun q => ⟨p.comp q⟩

def tensor (A B : Table K S) : Table K S := fun a x =>
  V.mul (A (project .left a) (project .left x)) (B (project .right a) (project .right x))

def arrow (A B : Table K S) : Table K S := fun e y =>
  V.imp (A (project .left y) (project .left e)) (B (project .right e) (project .right y))

theorem tensor_mono {A B C D : Table K S} (ab : Below V A B) (cd : Below V C D) :
    Below V (tensor V A C) (tensor V B D) := by
  obtain ⟨p⟩ := ab; obtain ⟨q⟩ := cd
  let left (f : Move K → Move K → Move K) (u v : Move K) := f (project .left u) (project .left v)
  let right (f : Move K → Move K → Move K) (u v : Move K) := f (project .right u) (project .right v)
  have lmon {f} (h : Mono₂ f) : Mono₂ (left f) := combine h (projection _ first_mono) (projection _ second_mono)
  have rmon {f} (h : Mono₂ f) : Mono₂ (right f) := combine h (projection _ first_mono) (projection _ second_mono)
  refine ⟨⟨_,_,combine pair_mono (lmon p.challenge_mono) (rmon q.challenge_mono),
    combine pair_mono (lmon p.answer_mono) (rmon q.answer_mono),?_⟩⟩
  intro a y; simp only [tensor,left_pair,right_pair]
  exact V.mono (p.valid _ _) (q.valid _ _)

theorem tensor_swap (A B : Table K S) : Below V (tensor V A B) (tensor V B A) := by
  let swap (a : Move K) := pair (project .right a) (project .left a)
  have mono : Mono swap := fun h => pair_mono (project_mono _ h) (project_mono _ h)
  refine ⟨⟨fun _ y => swap y,fun a _ => swap a,fun _ h => mono h,fun h _ => mono h,?_⟩⟩
  intro a y; simp only [tensor,swap,left_pair,right_pair]; rw [V.comm]; exact V.refl _

private def assocRight (a : Move K) := pair (project .left (project .left a))
  (pair (project .right (project .left a)) (project .right a))
private def assocLeft (a : Move K) := pair (pair (project .left a) (project .left (project .right a)))
  (project .right (project .right a))
private theorem assocRight_mono : Mono (assocRight (K := K)) := fun h =>
  pair_mono (project_mono _ (project_mono _ h)) (pair_mono (project_mono _ (project_mono _ h)) (project_mono _ h))
private theorem assocLeft_mono : Mono (assocLeft (K := K)) := fun h =>
  pair_mono (pair_mono (project_mono _ h) (project_mono _ (project_mono _ h))) (project_mono _ (project_mono _ h))

theorem tensor_assoc (A B C : Table K S) :
    Below V (tensor V (tensor V A B) C) (tensor V A (tensor V B C)) ∧
    Below V (tensor V A (tensor V B C)) (tensor V (tensor V A B) C) := by
  constructor
  · refine ⟨⟨fun _ y => assocLeft y,fun a _ => assocRight a,fun _ h => assocLeft_mono h,
      fun h _ => assocRight_mono h,?_⟩⟩
    intro a y; simp only [tensor,assocLeft,assocRight,left_pair,right_pair,V.assoc]; exact V.refl _
  · refine ⟨⟨fun _ y => assocRight y,fun a _ => assocLeft a,fun _ h => assocRight_mono h,
      fun h _ => assocLeft_mono h,?_⟩⟩
    intro a y; simp only [tensor,assocLeft,assocRight,left_pair,right_pair,V.assoc]; exact V.refl _

theorem unit (A : Table K S) :
    Below V (tensor V (fun _ _ => V.one) A) A ∧ Below V A (tensor V (fun _ _ => V.one) A) := by
  constructor
  · refine ⟨⟨_,_,combine pair_mono (const_mono Move.empty) second_mono,projection .right first_mono,?_⟩⟩
    intro a y; simp only [tensor,right_pair,V.unit]; exact V.refl _
  · refine ⟨⟨_,_,projection .right second_mono,combine pair_mono (const_mono Move.empty) first_mono,?_⟩⟩
    intro a y; simp only [tensor,right_pair,V.unit]; exact V.refl _

theorem resid (A B C : Table K S) : Below V (tensor V A B) C ↔ Below V B (arrow V A C) := by
  constructor
  · rintro ⟨p⟩
    -- The negative input to the residual contains the positive A move and the negative C move.
    let adapt (f : Move K → Move K → Move K) (b yz : Move K) := f (pair (project .left yz) b) (project .right yz)
    have lift {f} (m : Mono₂ f) : Mono₂ (adapt f) :=
      combine m (combine pair_mono (projection _ second_mono) first_mono) (projection _ second_mono)
    refine ⟨⟨_,_,projection .right (lift p.challenge_mono),
      combine pair_mono (projection .left (lift p.challenge_mono)) (lift p.answer_mono),?_⟩⟩
    intro b yz; simp only [arrow,left_pair,right_pair]
    exact V.resid.mp (by simpa only [tensor,left_pair,right_pair,adapt] using p.valid (pair (project .left yz) b) (project .right yz))
  · rintro ⟨p⟩
    let adapt (f : Move K → Move K → Move K) (ab z : Move K) := f (project .right ab) (pair (project .left ab) z)
    have lift {f} (m : Mono₂ f) : Mono₂ (adapt f) :=
      combine m (projection _ first_mono) (combine pair_mono (projection _ first_mono) second_mono)
    refine ⟨⟨_,_,combine pair_mono (projection .left (lift p.answer_mono)) (lift p.challenge_mono),
      projection .right (lift p.answer_mono),?_⟩⟩
    intro ab z; simp only [tensor,left_pair,right_pair]
    apply V.resid.mpr
    simpa only [arrow,left_pair,right_pair,adapt] using p.valid (project .right ab) (pair (project .left ab) z)

end Table
end CK.Coefficients
