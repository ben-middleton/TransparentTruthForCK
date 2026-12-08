import TransparentTruthForCK.ResponseMaps
import TransparentTruthForCK.PrimeFilter

namespace CK.ResponseDomain
abbrev Family (H : Type) := Move → H
variable (B : PositiveAlgebra H)

def Reduces (P Q : Family H) := ∃ f, Responds f ∧ ∀ u, B.le (P u) (Q (f u))

theorem reduces_iff (P Q : Family H) : Reduces B P Q ↔ taggedInputs.reduces B P Q := by
  constructor
  · rintro ⟨f,h,cmp⟩
    exact ⟨program f h.1,fun u => by simpa only [taggedInputs,app_program h] using cmp u⟩
  · rintro ⟨e,cmp⟩
    exact ⟨app e,responds_app (responds_const e) responds_id,cmp⟩

theorem red_refl (P : Family H) : Reduces B P P := ⟨id,responds_id,fun _ => B.refl _⟩
theorem red_trans {P Q R : Family H} (pq : Reduces B P Q) (qr : Reduces B Q R) :
    Reduces B P R := by
  obtain ⟨f,hf,h⟩ := pq; obtain ⟨g,hg,k⟩ := qr
  exact ⟨fun u => g (f u),responds_comp hf hg,fun u => B.trans (h u) (k _)⟩

def rawMeet (P Q : Family H) : Family H := fun a => B.meet (P (project 0 a)) (Q (project 1 a))
def rawInf (P : Nat → Family H) : Family H := fun a => B.infimum (fun i => P i (project i a))
def rawTensor (P Q : Family H) : Family H := fun a => B.tensor (P (project 0 a)) (Q (project 1 a))
noncomputable abbrev rawSup (P : Nat → Family H) : Family H := taggedInputs.taggedJoin B P
def either (p q : α) (i : Nat) := if i = 0 then p else q
noncomputable abbrev rawJoin (P Q : Family H) := rawSup B (either P Q)

theorem sup_at {u : Move} {i : Nat} (hi : u.has (.header i)) (P : Nat → Family H) :
    rawSup B P u = P i (project 0 u) := by
  simp only [rawSup,TaggedInputs.taggedJoin,taggedInputs,read_of_header hi]

theorem sup_at_tag (P : Nat → Family H) (i : Nat) (v : Move) :
    rawSup B P (tag i v) = P i v := by rw [sup_at B (i := i) rfl,project_tag]

theorem sup_at_missing {u : Move} (miss : ¬∃ i, u.has (.header i)) (P : Nat → Family H) :
    rawSup B P u = B.zero := by
  classical
  simp only [rawSup,TaggedInputs.taggedJoin,taggedInputs,read,dif_neg miss]

theorem rawMeet_glb (P Q R : Family H) :
    Reduces B R (rawMeet B P Q) ↔ Reduces B R P ∧ Reduces B R Q := by
  constructor
  · intro h
    exact ⟨red_trans B h ⟨project 0,responds_project _,fun _ => B.meet_left _ _⟩,
      red_trans B h ⟨project 1,responds_project _,fun _ => B.meet_right _ _⟩⟩
  · rintro ⟨⟨f,hf,cmp⟩,g,hg,cmp'⟩
    refine ⟨_,responds_pair hf hg,fun u => ?_⟩
    simp only [rawMeet,first_pair,second_pair]
    exact B.glb.mpr ⟨cmp u,cmp' u⟩

theorem rawInf_glb (P : Nat → Family H) (R : Family H) :
    Reduces B R (rawInf B P) ↔ ∀ i, Reduces B R (P i) := by
  constructor
  · intro h i
    exact red_trans B h ⟨project i,responds_project _,fun _ => B.countableGlb.mp (B.refl _) i⟩
  · intro all
    refine ⟨_,responds_tuple (fun i => (all i).choose_spec.1),fun u => B.countableGlb.mpr (fun i => ?_)⟩
    rw [project_tuple]
    exact (all i).choose_spec.2 u

theorem rawSup_lub (P : Nat → Family H) (R : Family H) :
    Reduces B (rawSup B P) R ↔ ∀ i, Reduces B (P i) R := by
  constructor
  · intro h i
    exact red_trans B (P := P i) (Q := rawSup B P) ⟨tag i,responds_tag _,fun v => by rw [sup_at_tag]; exact B.refl _⟩ h
  · intro hs
    let fs (s : Nat → Nat) (u : Move) := (hs (s 0)).choose (project 0 u)
    have hf s : Responds (fs s) := responds_comp (responds_project _) (hs _).choose_spec.1
    refine ⟨branch (fun _ => id) fs,responds_branch (fun _ => responds_id) hf,?_⟩
    intro u; classical
    by_cases hit : ∃ i, u.has (.header i)
    · obtain ⟨i,h⟩ := hit
      rw [sup_at B h,branch_selected (fun _ => i) (fun _ => h)]
      exact (hs i).choose_spec.2 _
    · rw [sup_at_missing B hit]; exact B.least _

theorem rawJoin_lub (P Q R : Family H) :
    Reduces B (rawJoin B P Q) R ↔ Reduces B P R ∧ Reduces B Q R := by
  rw [rawJoin,rawSup_lub]
  exact ⟨fun h => ⟨h 0,h 1⟩,fun ⟨hp,hq⟩ i => by cases i <;> assumption⟩

theorem rawTensor_mono {P Q R S : Family H} (pq : Reduces B P Q) (rs : Reduces B R S) :
    Reduces B (rawTensor B P R) (rawTensor B Q S) := by
  obtain ⟨f,hf,h⟩ := pq; obtain ⟨g,hg,k⟩ := rs
  refine ⟨_,responds_pair (responds_comp (responds_project 0) hf) (responds_comp (responds_project 1) hg),fun u => ?_⟩
  simp only [rawTensor,first_pair,second_pair]; exact B.mono (h _) (k _)

theorem rawTensor_swap (P Q : Family H) : Reduces B (rawTensor B P Q) (rawTensor B Q P) := by
  refine ⟨_,responds_pair (responds_project 1) (responds_project 0),fun u => ?_⟩
  simp only [rawTensor,first_pair,second_pair]; rw [B.comm]; exact B.refl _

theorem rawTensor_left (P Q R : Family H) :
    Reduces B (rawTensor B (rawTensor B P Q) R) (rawTensor B P (rawTensor B Q R)) := by
  refine ⟨_,responds_pair (responds_comp (responds_project 0) (responds_project 0))
    (responds_pair (responds_comp (responds_project 0) (responds_project 1)) (responds_project 1)),fun u => ?_⟩
  simp only [rawTensor,first_pair,second_pair,B.assoc]; exact B.refl _

theorem rawTensor_right (P Q R : Family H) :
    Reduces B (rawTensor B P (rawTensor B Q R)) (rawTensor B (rawTensor B P Q) R) := by
  refine ⟨_,responds_pair (responds_pair (responds_project 0) (responds_comp (responds_project 1) (responds_project 0)))
    (responds_comp (responds_project 1) (responds_project 1)),fun u => ?_⟩
  simp only [rawTensor,first_pair,second_pair,B.assoc]; exact B.refl _

/-- The coefficient meet in a family residual ranges over all possible moves. -/
structure MoveInf where
  op : (Move → H) → H
  glb : ∀ {a f}, B.le a (op f) ↔ ∀ u, B.le a (f u)

def rawArrow (J : MoveInf B) (P Q : Family H) : Family H :=
  fun e => J.op (fun v => B.arrow (P v) (Q (app e v)))

theorem raw_resid (J : MoveInf B) (P Q R : Family H) :
    Reduces B (rawTensor B P Q) R ↔ Reduces B Q (rawArrow B J P R) := by
  constructor
  · rintro ⟨f,hf,cmp⟩
    let g (u : Move) := f (pair (project 1 u) (project 0 u))
    have hg : Responds g := responds_comp (responds_pair (responds_project _) (responds_project _)) hf
    refine ⟨curry g hg,responds_curry hg,fun q => J.glb.mpr fun p => B.resid.mp ?_⟩
    simpa only [g,curry_apply,first_pair,second_pair,rawTensor] using cmp (pair p q)
  · rintro ⟨f,hf,cmp⟩
    refine ⟨_,responds_app (responds_comp (responds_project 1) hf) (responds_project 0),fun u => ?_⟩
    exact B.resid.mpr (J.glb.mp (cmp (project 1 u)) (project 0 u))

end CK.ResponseDomain
