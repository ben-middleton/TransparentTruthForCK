import TransparentTruthForCK.Parameters

namespace CK
theorem Deriv.padLeft {Δ : List (Formula n)} {A : Formula n} (d : Deriv Δ A) (xs : List (Formula n)) : Deriv (xs ++ Δ) A := by
  induction xs with
  | nil => exact d
  | cons _ _ ih => exact .weak ih

theorem Deriv.padRight {Δ : List (Formula n)} {A : Formula n} (d : Deriv Δ A) (xs : List (Formula n)) : Deriv (Δ ++ xs) A :=
  (d.padLeft xs).exchange List.perm_append_comm

namespace Henkin
abbrev Sent := Form 0
abbrev Theory := Sent → Prop

/-- The list Δ records open occurrences. A further finite list supplies axioms
from Γ, uniformly under every specialization of the fresh parameters. -/
def From (Γ : Theory) (Δ : List Sent) (a : Sent) : Prop :=
  ∃ xs : List Sent, (∀ x ∈ xs, Γ x) ∧ ∀ m (p : Params m),
    Deriv (Δ.map (fun x => x.closed p) ++ xs.map (fun x => x.closed p)) (a.closed p)

abbrev Conseq (Γ : Theory) (a : Sent) := From Γ [] a

namespace From
variable {Γ : Theory} {Δ Θ Λ : List Sent} {a b c j : Sent}

theorem direct (proof : ∀ m (p : Params m), Deriv (Δ.map (fun x => x.closed p)) (a.closed p)) :
    From Γ Δ a := ⟨[],by simp,fun m p => by simpa using proof m p⟩

theorem axiomOf (h : Γ a) : Conseq Γ a :=
  ⟨[a],by simpa using h,fun _ _ => .ident⟩

theorem ident : From Γ [a] a := direct (fun _ _ => .ident)

theorem mono (d : From Γ Δ a) (incl : ∀ x, Γ x → Γ' x) : From Γ' Δ a := by
  obtain ⟨xs,h,proof⟩ := d
  exact ⟨xs,fun x m => incl x (h x m),proof⟩

theorem exchange (perm : Δ.Perm Θ) (d : From Γ Δ a) : From Γ Θ a := by
  obtain ⟨xs,h,proof⟩ := d
  exact ⟨xs,h,fun m p => (proof m p).exchange ((perm.map _).append_right _)⟩

theorem weak (d : From Γ Δ b) : From Γ (a :: Δ) b := by
  obtain ⟨xs,h,proof⟩ := d
  exact ⟨xs,h,fun m p => .weak (proof m p)⟩

theorem impI (d : From Γ (a :: Δ) b) : From Γ Δ (Form.impl a b) := by
  obtain ⟨xs,h,proof⟩ := d
  exact ⟨xs,h,fun m p => .impI (proof m p)⟩

private theorem regroup (u x v y : List α) : ((u ++ x) ++ (v ++ y)).Perm ((u ++ v) ++ (x ++ y)) := by
  simpa only [List.append_assoc] using
    (((List.perm_append_comm (l₁ := x) (l₂ := v)).append_right y).append_left u)

theorem cut (l : From Γ Δ a) (r : From Γ (a :: Θ) b) : From Γ (Δ ++ Θ) b := by
  obtain ⟨xs,h,d⟩ := l
  obtain ⟨ys,k,e⟩ := r
  refine ⟨xs ++ ys,fun x mem => (List.mem_append.mp mem).elim (h x) (k x),fun m p => ?_⟩
  simp only [List.map_append]
  exact ((d m p).cut (e m p)).exchange (regroup ..)

theorem mp (l : From Γ Δ (Form.impl a b)) (r : From Γ Θ a) : From Γ (Δ ++ Θ) b := by
  obtain ⟨xs,h,d⟩ := l
  obtain ⟨ys,k,e⟩ := r
  refine ⟨xs ++ ys,fun x mem => (List.mem_append.mp mem).elim (h x) (k x),fun m p => ?_⟩
  simp only [List.map_append]
  exact (Deriv.mp (d m p) (e m p)).exchange (regroup ..)

private theorem shared (d : From Γ Δ a) (e : From Γ Θ b)
    (rule : ∀ m (p : Params m) (tail : List (Formula m)),
      Deriv (Δ.map (fun x => x.closed p) ++ tail) (a.closed p) →
      Deriv (Θ.map (fun x => x.closed p) ++ tail) (b.closed p) →
      Deriv (Λ.map (fun x => x.closed p) ++ tail) (c.closed p)) : From Γ Λ c := by
  obtain ⟨xs,h,d⟩ := d
  obtain ⟨ys,k,e⟩ := e
  refine ⟨xs ++ ys,fun x mem => (List.mem_append.mp mem).elim (h x) (k x),fun m p => ?_⟩
  simp only [List.map_append]
  apply rule
  · simpa only [List.append_assoc] using (d m p).padRight (ys.map (fun x => x.closed p))
  · have pad := (e m p).padRight (xs.map (fun x => x.closed p))
    rw [List.append_assoc] at pad
    exact pad.exchange (List.perm_append_comm.append_left _)

theorem andI (d : From Γ Δ a) (e : From Γ Δ b) : From Γ Δ (Form.conj a b) :=
  shared d e (fun _ _ _ l r => .andI l r)

theorem orE (d : From Γ (a :: Δ) c) (e : From Γ (b :: Δ) c) : From Γ (Form.disj a b :: Δ) c :=
  shared d e (fun _ _ _ l r => .orE l r)

theorem fusionI (d : From Γ Δ a) (e : From Γ Θ b) : From Γ (Δ ++ Θ) (Form.fusion a b) := by
  obtain ⟨xs,h,d⟩ := d
  obtain ⟨ys,k,e⟩ := e
  refine ⟨xs ++ ys,fun x mem => (List.mem_append.mp mem).elim (h x) (k x),fun m p => ?_⟩
  simp only [List.map_append]
  exact (Deriv.fusionI (d m p) (e m p)).exchange (regroup ..)

theorem fusionE (d : From Γ (a :: b :: Δ) c) : From Γ (Form.fusion a b :: Δ) c := by
  obtain ⟨xs,h,proof⟩ := d
  exact ⟨xs,h,fun m p => (proof m p).fusionE⟩

theorem member (h : a ∈ Δ) : From Γ Δ a := by
  obtain ⟨l,r,rfl⟩ := List.append_of_mem h
  exact direct fun _ p => by
    simp only [List.map_append,List.map_cons]
    exact (Deriv.ident.padRight _).padLeft _

/-- A finite proof may use each consequence of Γ as a reusable axiom. -/
theorem substituteAxioms (d : From Γ Δ a) (supply : ∀ x, Γ x → Conseq Γ' x) :
    From Γ' Δ a := by
  obtain ⟨xs,h,proof⟩ := d
  induction xs generalizing Δ with
  | nil => exact direct fun m p => by simpa using proof m p
  | cons x xs ih =>
    have moved : From Γ' (x :: Δ) a := ih (fun t mem => h t (List.mem_cons_of_mem _ mem))
      (fun m p => (proof m p).exchange List.perm_middle)
    exact cut (supply x (h x (by simp))) moved

/-- If adding a hypothesis forces a rejected sentence, rejecting the hypothesis
as another disjunct preserves underivability. -/
theorem reject (d : Conseq (fun x => Γ x ∨ x = a) j) (joined : Conseq Γ (Form.disj j a)) :
    Conseq Γ j := by
  obtain ⟨xs,h,proof⟩ := d
  have aux (xs : List Sent) (h : ∀ x ∈ xs, Γ x ∨ x = a) (Δ : List Sent)
      (pr : From Γ (xs ++ Δ) j) : From Γ Δ j := by
    induction xs generalizing Δ with
    | nil => exact pr
    | cons x xs ih =>
      have branch := ih (fun y m => h y (List.mem_cons_of_mem _ m)) (x :: Δ)
        (pr.exchange (List.perm_middle.symm))
      rcases h x (by simp) with hx|rfl
      · exact cut (axiomOf hx) branch
      · exact cut joined (orE (member (by simp)) branch)
  exact aux xs h [] (direct fun m p => by simpa using proof m p)

end From
end Henkin
end CK
