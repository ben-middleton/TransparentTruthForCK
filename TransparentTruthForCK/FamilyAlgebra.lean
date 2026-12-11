import TransparentTruthForCK.AlgebraQuotient
import TransparentTruthForCK.FamilyOrder

namespace CK.ResponseDomain
variable (B : PositiveAlgebra H)

private theorem meet_sup_forward (P : Family H) (Q : Nat → Family H) :
    Reduces B (rawMeet B P (rawSup B Q)) (rawSup B (fun i => rawMeet B P (Q i))) := by
  classical
  let make (s : Nat → Nat) (u : Move) := tag (s 0) (pair (project 0 u) (project 0 (project 1 u)))
  have hm s : Responds (make s) := responds_comp (responds_pair (responds_project 0)
    (responds_comp (responds_project 1) (responds_project 0))) (responds_tag _)
  refine ⟨_,responds_branch (queries := fun _ => project 1) (fun _ => responds_project _) hm,fun u => ?_⟩
  by_cases header : ∃ i, (project 1 u).has (.header i)
  · obtain ⟨i,hi⟩ := header
    rw [branch_selected (fun _ => i) (fun _ => hi)]
    simp only [make,sup_at_tag,rawMeet,first_pair,second_pair,sup_at B hi]
    exact B.refl _
  · exact B.trans (B.meet_right _ _) (by rw [sup_at_missing B header]; exact B.least _)

private noncomputable def distribute (s : Nat → Nat) (u : Move) : Move := by
  classical
  exact if h : ∃ i, s i = 0 then tag 0 (project 0 (project h.choose u))
    else tag 1 (tuple (fun i => project 0 (project i u)))

private theorem join_inf_backward (P : Family H) (Q : Nat → Family H) :
    Reduces B (rawInf B (fun i => rawJoin B P (Q i))) (rawJoin B P (rawInf B Q)) := by
  classical
  have hd s : Responds (distribute s) := by
    unfold distribute
    by_cases h : ∃ i, s i = 0
    · simp only [dif_pos h]
      exact responds_comp (responds_comp (responds_project _) (responds_project _)) (responds_tag _)
    · simp only [dif_neg h]
      exact responds_comp (responds_tuple (fun _ => responds_comp (responds_project _) (responds_project _))) (responds_tag _)
  refine ⟨_,responds_branch (queries := project) responds_project hd,fun u => ?_⟩
  have bound (i : Nat) : B.le (rawInf B (fun j => rawJoin B P (Q j)) u) (rawSup B (either P (Q i)) (project i u)) :=
    B.countableGlb.mp (B.refl (rawInf B (fun j => rawJoin B P (Q j)) u)) i
  by_cases valid : ∀ i, ∃ k, (project i u).has (.header k)
  · let s (i : Nat) := (valid i).choose
    have hs i : (project i u).has (.header (s i)) := (valid i).choose_spec
    rw [branch_selected s hs]
    by_cases left : ∃ i, s i = 0
    · simp only [distribute,dif_pos left,rawJoin,sup_at_tag,either,if_true]
      have b := bound left.choose
      rw [sup_at B (hs _),either,left.choose_spec,if_pos rfl] at b
      exact b
    · simp only [distribute,dif_neg left,rawJoin,sup_at_tag,either,if_false,Nat.one_ne_zero]
      apply B.countableGlb.mpr; intro i
      have b := bound i
      rw [sup_at B (hs i),either,if_neg (fun hi => left ⟨i,hi⟩)] at b
      simpa only [project_tuple] using b
  · obtain ⟨i,hi⟩ := Classical.not_forall.mp valid
    have b := bound i
    rw [sup_at_missing B hi] at b
    exact B.trans b (B.least _)

private def equivalent (P Q : Family H) := Reduces B P Q ∧ Reduces B Q P
private def setoid : Setoid (Family H) where
  r := equivalent B
  iseqv := ⟨fun _ => ⟨red_refl B _,red_refl B _⟩,fun h => ⟨h.2,h.1⟩,
    fun h k => ⟨red_trans B h.1 k.1,red_trans B k.2 h.2⟩⟩

def FamilyValue := Quotient (setoid B)
def ofFamily (P : Family H) : FamilyValue B := Quotient.mk _ P
noncomputable def representative (q : FamilyValue B) : Family H := (Quotient.exists_rep q).choose
@[simp] theorem of_representative (q : FamilyValue B) : ofFamily B (representative B q) = q :=
  (Quotient.exists_rep q).choose_spec

theorem ofFamily_eq {P Q : Family H} : ofFamily B P = ofFamily B Q ↔ Reduces B P Q ∧ Reduces B Q P :=
  ⟨fun h => Quotient.exact (s := setoid B) h,fun h => Quotient.sound (s := setoid B) h⟩

def familyLe (p q : FamilyValue B) : Prop :=
  Quotient.liftOn₂ p q (Reduces B) (fun _ _ _ _ a b => propext
    ⟨fun h => red_trans B a.2 (red_trans B h b.1),fun h => red_trans B a.1 (red_trans B h b.2)⟩)

@[simp] theorem le_ofFamily (P Q : Family H) : familyLe B (ofFamily B P) (ofFamily B Q) ↔ Reduces B P Q := Iff.rfl

/-- Use the common quotient construction. Only the residual depends on J. -/
noncomputable def presentation (J : MoveInf B) : PreAlgebra (Family H) where
  zero := fun _ => B.zero
  one := fun _ => B.one
  meet := rawMeet B
  join := rawJoin B
  tensor := rawTensor B
  arrow := rawArrow B J
  infimum := rawInf B
  supremum := rawSup B
  le := Reduces B
  refl := red_refl B
  trans := red_trans B
  least := fun _ => ⟨id,responds_id,fun _ => B.least _⟩
  greatest := fun _ => ⟨id,responds_id,fun _ => B.greatest _⟩
  comm := rawTensor_swap B
  unit a :=
    ⟨⟨project 1,responds_project _,fun u => by simp only [rawTensor,B.unit]; exact B.refl _⟩,
     ⟨_,responds_pair (responds_const empty) responds_id,fun u => by
       simp only [rawTensor,second_pair,B.unit]; exact B.refl _⟩⟩
  assoc a b c := ⟨rawTensor_left ..,rawTensor_right ..⟩
  mono := rawTensor_mono B
  resid := raw_resid B J _ _ _
  glb := rawMeet_glb B _ _ _
  lub := rawJoin_lub B _ _ _
  countableGlb := rawInf_glb B _ _
  countableLub := rawSup_lub B _ _

noncomputable def familyAlgebra (J : MoveInf B) : PositiveAlgebra (FamilyValue B) :=
  (presentation B J).algebra

namespace FamilyValue
variable (J : MoveInf B)
theorem meet (P Q : Family H) :
    (familyAlgebra B J).meet (ofFamily B P) (ofFamily B Q) = ofFamily B (rawMeet B P Q) :=
  (presentation B J).binary_meet P Q
theorem join (P Q : Family H) :
    (familyAlgebra B J).join (ofFamily B P) (ofFamily B Q) = ofFamily B (rawJoin B P Q) :=
  (presentation B J).binary_join P Q
theorem tensor (P Q : Family H) :
    (familyAlgebra B J).tensor (ofFamily B P) (ofFamily B Q) = ofFamily B (rawTensor B P Q) :=
  (presentation B J).binary_tensor P Q
theorem arrow (P Q : Family H) :
    (familyAlgebra B J).arrow (ofFamily B P) (ofFamily B Q) = ofFamily B (rawArrow B J P Q) :=
  (presentation B J).binary_arrow P Q
theorem infimum (P : Nat → Family H) :
    (familyAlgebra B J).infimum (fun i => ofFamily B (P i)) = ofFamily B (rawInf B P) :=
  (presentation B J).many_inf P
theorem supremum (P : Nat → Family H) :
    (familyAlgebra B J).supremum (fun i => ofFamily B (P i)) = ofFamily B (rawSup B P) :=
  (presentation B J).many_sup P

theorem nontrivial (h : B.one ≠ B.zero) : (familyAlgebra B J).one ≠ (familyAlgebra B J).zero := by
  intro eq
  obtain ⟨_,_,cmp⟩ := ((ofFamily_eq B).mp eq).1
  exact h (B.antisymm (cmp empty) (B.least _))

private theorem eq_one {P : Family H} : ofFamily B P = (familyAlgebra B J).one ↔
    taggedInputs.reduces B (fun _ => B.one) P := by
  rw [← reduces_iff]
  exact ⟨fun eq => ((ofFamily_eq B).mp eq).2,fun h =>
    (ofFamily_eq B).mpr ⟨⟨id,responds_id,fun _ => B.greatest _⟩,h⟩⟩

theorem prime (h : B.one ≠ B.zero) (f : Nat → FamilyValue B)
    (top : (familyAlgebra B J).supremum f = (familyAlgebra B J).one) :
    ∃ i, f i = (familyAlgebra B J).one := by
  let P i := representative B (f i)
  change ofFamily B (rawSup B P) = _ at top
  obtain ⟨i,hi⟩ := (taggedInputs.unit_taggedJoin B h P).mp ((eq_one B J).mp top)
  exact ⟨i,(of_representative B (f i)).symm.trans ((eq_one B J).mpr hi)⟩

theorem bounds : DistributiveBounds (familyAlgebra B J).toValueOps (familyAlgebra B J).le := by
  let L := familyAlgebra B J
  have reps (f : Nat → FamilyValue B) : ∃ P : Nat → Family H, (fun i => ofFamily B (P i)) = f :=
    ⟨fun i => representative B (f i),funext fun i => of_representative ..⟩
  refine ⟨L.countableLub,L.countableGlb,?_,?_⟩
  all_goals intro x f; apply L.antisymm
  · obtain ⟨P,rfl⟩ := reps f
    rw [← of_representative B x]
    simp only [L,supremum,meet]
    exact meet_sup_forward B _ P
  · exact L.countableLub.mpr (fun i => L.meet_mono (L.refl _) (L.countableLub.mp (L.refl _) i))
  · apply L.countableGlb.mpr
    intro i; apply L.lub.mpr
    exact ⟨L.join_left _ _,L.trans (L.countableGlb.mp (L.refl _) i) (L.join_right _ _)⟩
  · obtain ⟨P,rfl⟩ := reps f
    rw [← of_representative B x]
    simp only [L,infimum,join]
    exact join_inf_backward B _ P

end FamilyValue

end CK.ResponseDomain
