import TransparentTruthForCK.Frame

namespace CK
namespace Maximal

private def subset_refl (s : Region α) : Sub s s := fun _ => id
private def subset_trans {s t u : Region α} (h : Sub s t) (k : Sub t u) : Sub s u :=
  fun a v => k a (h a v)
private def sub_antisymm {s t : Region α} (h : Sub s t) (k : Sub t s) : s = t :=
  region_ext fun a => ⟨h a,k a⟩

private def unionAll (H : Region (Region α)) : Region α := fun a => ∃ s, H s ∧ s a
private theorem subset_union {H : Region (Region α)} {s} (h : H s) : Sub s (unionAll H) :=
  fun _ v => ⟨s,h,v⟩

/-- The tower starts at the empty set and closes under successor and unions. -/
private inductive Tower (f : Region α → Region α) : Region (Region α) where
  | succ {s} : Tower f s → Tower f (f s)
  | union (H : Region (Region α)) : (∀ s, H s → Tower f s) → Tower f (unionAll H)

private def Extreme (f : Region α → Region α) (s : Region α) :=
  ∀ t, Tower f t → Sub t s → t ≠ s → Sub (f t) s

private theorem compare {f : Region α → Region α} (inc : ∀ s, Sub s (f s))
    {s : Region α} (ex : Extreme f s) {t : Region α} (h : Tower f t) :
    Sub t s ∨ Sub (f s) t := by
  classical
  induction h with
  | @succ t ht ih =>
    rcases ih with lo | hi
    · by_cases eq : t = s
      · subst t; exact Or.inr (subset_refl _)
      · exact Or.inl (ex t ht lo eq)
    · exact Or.inr (subset_trans hi (inc _))
  | union H _ ih =>
    by_cases all : ∀ t, H t → Sub t s
    · exact Or.inl fun a ⟨t,ht,v⟩ => all t ht a v
    · obtain ⟨t,ht,no⟩ : ∃ t, H t ∧ ¬ Sub t s := by simpa using all
      exact Or.inr (subset_trans ((ih t ht).resolve_left no) (subset_union ht))

private theorem extreme {f : Region α → Region α} (inc : ∀ s, Sub s (f s))
    {s : Region α} (h : Tower f s) : Extreme f s := by
  classical
  induction h with
  | @succ s _ ih =>
    intro t ht lo ne
    have ts := (compare inc ih ht).resolve_right (fun st => ne (sub_antisymm lo st))
    by_cases eq : t = s
    · subst t; exact subset_refl _
    · exact subset_trans (ih t ht ts eq) (inc s)
  | union H _ ih =>
    intro t ht lo ne
    have notAll : ¬ ∀ s, H s → Sub s t := by
      intro all
      exact ne (sub_antisymm lo fun a ⟨s,hs,av⟩ => all s hs a av)
    obtain ⟨s,hs,no⟩ : ∃ s, H s ∧ ¬ Sub s t := by simpa using notAll
    have ts := (compare inc (ih s hs) ht).resolve_right (fun fs => no (subset_trans (inc s) fs))
    exact subset_trans (ih s hs t ht ts (fun eq => no (eq ▸ subset_refl _))) (subset_union hs)

/-- A family containing the empty set and closed under unions of inclusion chains
has a maximal member. This proof uses classical choice for an increasing successor. -/
theorem exists_maximal (P : Region (Region α))
    (closed : ∀ H : Region (Region α), (∀ s, H s → P s) →
      (∀ s, H s → ∀ t, H t → Sub s t ∨ Sub t s) → P (fun a => ∃ s, H s ∧ s a)) :
    ∃ s, P s ∧ ∀ t, P t → Sub s t → Sub t s := by
  classical
  let larger (s t : Region α) := P t ∧ Sub s t ∧ ¬ Sub t s
  let f (s : Region α) := if h : ∃ t, larger s t then h.choose else s
  have inc (s) : Sub s (f s) := by
    dsimp only [f]; split
    · next h => exact h.choose_spec.2.1
    · exact subset_refl _
  have stays (s) (ps : P s) : P (f s) := by
    dsimp only [f]; split
    · next h => exact h.choose_spec.1
    · exact ps
  have valid (s) (hs : Tower f s) : P s := by
    induction hs with
    | succ _ ih => exact stays _ ih
    | union H hh ih =>
      apply closed H ih
      intro s hs t ht
      exact (compare inc (extreme inc (hh s hs)) (hh t ht)).elim
        (fun ts => Or.inr ts) (fun fs => Or.inl (subset_trans (inc _) fs))
  let m := unionAll (Tower f)
  have hm : Tower f m := Tower.union _ (fun _ => id)
  refine ⟨m,valid m hm,?_⟩
  intro t pt mt
  apply Classical.byContradiction; intro fail
  have more : ∃ t, larger m t := ⟨t,pt,mt,fail⟩
  have fm : Sub (f m) m := subset_union (Tower.succ hm)
  dsimp only [f] at fm
  rw [dif_pos more] at fm
  exact more.choose_spec.2.2 fm

end Maximal
end CK
