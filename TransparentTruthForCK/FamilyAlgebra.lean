import TransparentTruthForCK.FamilyOrder
import TransparentTruthForCK.Representation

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

private theorem le_rep (p q : FamilyValue B) : familyLe B p q ↔ Reduces B (representative B p) (representative B q) := by
  rw [← le_ofFamily,of_representative,of_representative]

private theorem binary_congr (op : Family H → Family H → Family H)
    (mono : ∀ {P Q R S}, Reduces B P Q → Reduces B R S → Reduces B (op P R) (op Q S))
    {P Q R S} (p : ofFamily B P = ofFamily B Q) (r : ofFamily B R = ofFamily B S) :
    ofFamily B (op P R) = ofFamily B (op Q S) :=
  (ofFamily_eq B).mpr ⟨mono ((ofFamily_eq B).mp p).1 ((ofFamily_eq B).mp r).1,
    mono ((ofFamily_eq B).mp p).2 ((ofFamily_eq B).mp r).2⟩

private theorem meet_mono {P Q R S : Family H} (pq : Reduces B P Q) (rs : Reduces B R S) :
    Reduces B (rawMeet B P R) (rawMeet B Q S) := by
  obtain ⟨p,r⟩ := (rawMeet_glb B P R _).mp (red_refl B _)
  exact (rawMeet_glb B Q S _).mpr ⟨red_trans B p pq,red_trans B r rs⟩

private theorem join_mono {P Q R S : Family H} (pq : Reduces B P Q) (rs : Reduces B R S) :
    Reduces B (rawJoin B P R) (rawJoin B Q S) := by
  obtain ⟨q,s⟩ := (rawJoin_lub B Q S _).mp (red_refl B _)
  exact (rawJoin_lub B P R _).mpr ⟨red_trans B pq q,red_trans B rs s⟩

private theorem arrow_mono (J : MoveInf B) {P Q R S : Family H} (qp : Reduces B Q P) (rs : Reduces B R S) :
    Reduces B (rawArrow B J P R) (rawArrow B J Q S) := by
  have eval := (raw_resid B J P (rawArrow B J P R) R).mpr (red_refl B _)
  exact (raw_resid B J Q _ S).mp (red_trans B (rawTensor_mono B qp (red_refl B _)) (red_trans B eval rs))

private theorem inf_mono {P Q : Nat → Family H} (h : ∀ i, Reduces B (P i) (Q i)) :
    Reduces B (rawInf B P) (rawInf B Q) :=
  (rawInf_glb B Q _).mpr fun i => red_trans B ((rawInf_glb B P _).mp (red_refl B _) i) (h i)

private theorem sup_mono {P Q : Nat → Family H} (h : ∀ i, Reduces B (P i) (Q i)) :
    Reduces B (rawSup B P) (rawSup B Q) :=
  (rawSup_lub B P _).mpr fun i => red_trans B (h i) ((rawSup_lub B Q _).mp (red_refl B _) i)

private noncomputable def liftTwo (op : Family H → Family H → Family H) (p q : FamilyValue B) :=
  ofFamily B (op (representative B p) (representative B q))
private noncomputable def liftMany (op : (Nat → Family H) → Family H) (f : Nat → FamilyValue B) :=
  ofFamily B (op (fun i => representative B (f i)))

private theorem liftTwo_of (op : Family H → Family H → Family H)
    (cong : ∀ {P Q R S}, ofFamily B P = ofFamily B Q → ofFamily B R = ofFamily B S →
      ofFamily B (op P R) = ofFamily B (op Q S)) (P R : Family H) :
    liftTwo B op (ofFamily B P) (ofFamily B R) = ofFamily B (op P R) :=
  cong (of_representative B _) (of_representative B _)

private theorem liftMany_of (op : (Nat → Family H) → Family H)
    (mono : ∀ {P Q}, (∀ i, Reduces B (P i) (Q i)) → Reduces B (op P) (op Q)) (P : Nat → Family H) :
    liftMany B op (fun i => ofFamily B (P i)) = ofFamily B (op P) := by
  have eq i := (ofFamily_eq B).mp (of_representative B (ofFamily B (P i)))
  exact (ofFamily_eq B).mpr ⟨mono (fun i => (eq i).1),mono (fun i => (eq i).2)⟩

private theorem lift_tensor (p q : Family H) : liftTwo B (rawTensor B) (ofFamily B p) (ofFamily B q) = ofFamily B (rawTensor B p q) :=
  liftTwo_of B _ (binary_congr B _ (rawTensor_mono B)) _ _
private theorem lift_meet (p q : Family H) : liftTwo B (rawMeet B) (ofFamily B p) (ofFamily B q) = ofFamily B (rawMeet B p q) :=
  liftTwo_of B _ (binary_congr B _ (meet_mono B)) _ _
private theorem lift_join (p q : Family H) : liftTwo B (rawJoin B) (ofFamily B p) (ofFamily B q) = ofFamily B (rawJoin B p q) :=
  liftTwo_of B _ (binary_congr B _ (join_mono B)) _ _
private theorem lift_arrow (J : MoveInf B) (p q : Family H) :
    liftTwo B (rawArrow B J) (ofFamily B p) (ofFamily B q) = ofFamily B (rawArrow B J p q) :=
  liftTwo_of B _ (fun h k => (ofFamily_eq B).mpr ⟨arrow_mono B J ((ofFamily_eq B).mp h).2 ((ofFamily_eq B).mp k).1,
    arrow_mono B J ((ofFamily_eq B).mp h).1 ((ofFamily_eq B).mp k).2⟩) _ _
private theorem lift_inf (f : Nat → Family H) : liftMany B (rawInf B) (fun i => ofFamily B (f i)) = ofFamily B (rawInf B f) :=
  liftMany_of B _ (inf_mono B) f
private theorem lift_sup (f : Nat → Family H) : liftMany B (rawSup B) (fun i => ofFamily B (f i)) = ofFamily B (rawSup B f) :=
  liftMany_of B _ (sup_mono B) f

noncomputable def familyAlgebra (J : MoveInf B) : PositiveAlgebra (FamilyValue B) where
  zero := ofFamily B (fun _ => B.zero)
  one := ofFamily B (fun _ => B.one)
  meet := liftTwo B (rawMeet B)
  join := liftTwo B (rawJoin B)
  tensor := liftTwo B (rawTensor B)
  arrow := liftTwo B (rawArrow B J)
  infimum := liftMany B (rawInf B)
  supremum := liftMany B (rawSup B)
  le := familyLe B
  refl := by rintro ⟨a⟩; exact red_refl B a
  trans := by rintro ⟨a⟩ ⟨b⟩ ⟨c⟩; exact red_trans B
  antisymm := by rintro ⟨a⟩ ⟨b⟩ ab ba; exact (ofFamily_eq B).mpr ⟨ab,ba⟩
  least := by rintro ⟨a⟩; exact ⟨id,responds_id,fun _ => B.least _⟩
  greatest := by rintro ⟨a⟩; exact ⟨id,responds_id,fun _ => B.greatest _⟩
  comm := by
    rintro ⟨a⟩ ⟨b⟩; change liftTwo _ _ (ofFamily _ _) (ofFamily _ _) = liftTwo _ _ (ofFamily _ _) (ofFamily _ _)
    simp only [lift_tensor,ofFamily_eq]; exact ⟨rawTensor_swap B a b,rawTensor_swap B b a⟩
  unit := by
    rintro ⟨a⟩; change liftTwo _ _ (ofFamily _ _) (ofFamily _ _) = ofFamily _ _
    rw [lift_tensor,ofFamily_eq]
    exact ⟨⟨project 1,responds_project _,fun u => by simp only [rawTensor,B.unit]; exact B.refl _⟩,
      ⟨_,responds_pair (responds_const empty) responds_id,fun u => by simp only [rawTensor,second_pair,B.unit]; exact B.refl _⟩⟩
  assoc := by
    rintro ⟨a⟩ ⟨b⟩ ⟨c⟩
    change liftTwo _ _ (liftTwo _ _ (ofFamily _ _) (ofFamily _ _)) (ofFamily _ _) =
      liftTwo _ _ (ofFamily _ _) (liftTwo _ _ (ofFamily _ _) (ofFamily _ _))
    simp only [lift_tensor,ofFamily_eq]; exact ⟨rawTensor_left ..,rawTensor_right ..⟩
  mono := by
    rintro ⟨a⟩ ⟨b⟩ ⟨c⟩ ⟨d⟩ ab cd
    change familyLe _ (liftTwo _ _ (ofFamily _ _) (ofFamily _ _)) (liftTwo _ _ (ofFamily _ _) (ofFamily _ _))
    simp only [lift_tensor,le_ofFamily]; exact rawTensor_mono B ab cd
  resid := by
    rintro ⟨a⟩ ⟨b⟩ ⟨c⟩
    change familyLe _ (liftTwo _ _ (ofFamily _ _) (ofFamily _ _)) (ofFamily _ _) ↔
      familyLe _ (ofFamily _ _) (liftTwo _ _ (ofFamily _ _) (ofFamily _ _))
    simp only [lift_tensor,lift_arrow,le_ofFamily]; exact raw_resid ..
  glb := by
    rintro ⟨a⟩ ⟨b⟩ ⟨c⟩
    change familyLe _ (ofFamily _ _) (liftTwo _ _ (ofFamily _ _) (ofFamily _ _)) ↔ _
    rw [lift_meet]; exact rawMeet_glb ..
  lub := by
    rintro ⟨a⟩ ⟨b⟩ ⟨c⟩
    change familyLe _ (liftTwo _ _ (ofFamily _ _) (ofFamily _ _)) (ofFamily _ _) ↔ _
    rw [lift_join]; exact rawJoin_lub ..
  countableGlb := by
    intro a f
    change familyLe _ a (ofFamily _ _) ↔ _
    rw [← of_representative B a]
    simp only [le_ofFamily,rawInf_glb]; exact forall_congr' fun i => (le_rep B _ _).symm.trans (by rw [of_representative])
  countableLub := by
    intro a f
    change familyLe _ (ofFamily _ _) a ↔ _
    rw [← of_representative B a]
    simp only [le_ofFamily,rawSup_lub]; exact forall_congr' fun i => (le_rep B _ _).symm.trans (by rw [of_representative])

namespace FamilyValue
variable (J : MoveInf B)
theorem meet (P Q : Family H) :
    (familyAlgebra B J).meet (ofFamily B P) (ofFamily B Q) = ofFamily B (rawMeet B P Q) := lift_meet ..
theorem join (P Q : Family H) :
    (familyAlgebra B J).join (ofFamily B P) (ofFamily B Q) = ofFamily B (rawJoin B P Q) := lift_join ..
theorem tensor (P Q : Family H) :
    (familyAlgebra B J).tensor (ofFamily B P) (ofFamily B Q) = ofFamily B (rawTensor B P Q) := lift_tensor ..
theorem arrow (P Q : Family H) :
    (familyAlgebra B J).arrow (ofFamily B P) (ofFamily B Q) = ofFamily B (rawArrow B J P Q) := lift_arrow ..
theorem infimum (P : Nat → Family H) :
    (familyAlgebra B J).infimum (fun i => ofFamily B (P i)) = ofFamily B (rawInf B P) := lift_inf ..
theorem supremum (P : Nat → Family H) :
    (familyAlgebra B J).supremum (fun i => ofFamily B (P i)) = ofFamily B (rawSup B P) := lift_sup ..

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
  refine ⟨L.countableLub,L.countableGlb,?_,?_⟩
  · intro x f
    let X := representative B x
    let P i := representative B (f i)
    have eq (i) : ofFamily B (P i) = f i := of_representative ..
    have xe : ofFamily B X = x := of_representative ..
    apply L.antisymm
    · change L.le (L.meet x (L.supremum f)) (L.supremum (fun i => L.meet x (f i)))
      rw [← xe, ← funext eq]
      simp only [L,supremum,meet]
      exact meet_sup_forward B X P
    · exact L.countableLub.mpr (fun i => L.meet_mono (L.refl _) (L.countableLub.mp (L.refl _) i))
  · intro x f
    let X := representative B x
    let P i := representative B (f i)
    have eq (i) : ofFamily B (P i) = f i := of_representative ..
    have xe : ofFamily B X = x := of_representative ..
    apply L.antisymm
    · apply L.countableGlb.mpr
      intro i; apply L.lub.mpr
      exact ⟨L.join_left _ _,L.trans (L.countableGlb.mp (L.refl _) i) (L.join_right _ _)⟩
    · change L.le (L.infimum (fun i => L.join x (f i))) (L.join x (L.infimum f))
      rw [← xe, ← funext eq]
      simp only [L,infimum,join]
      exact join_inf_backward B X P
end FamilyValue

end CK.ResponseDomain
