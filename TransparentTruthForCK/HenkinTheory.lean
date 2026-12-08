import TransparentTruthForCK.QuantifierRules

namespace CK.Henkin

def Uses {α : Nat → Type} [Substitution α] (a : Expr α n) (k : Nat) :=
  ∀ {m} (p q : Params m) (v : Env (Term m) n),
    (∀ i, i < k → p i = q i) → a.run p v = a.run q v

theorem Uses.mono {α : Nat → Type} [Substitution α] {a : Expr α n}
    (h : Uses a k) (l : k ≤ j) : Uses a j :=
  fun p q v agree => h p q v (fun i lt => agree i (Nat.lt_of_lt_of_le lt l))

theorem uses_support {α : Nat → Type} [Substitution α] (a : Expr α n) : Uses a a.support :=
  fun _ _ v => a.agree v

private def fresh (p : Params m) (c : Nat) : Params (m+1) :=
  fun i => if i = c then .var 0 else (p i).shift

private theorem closed_fresh (a : Sent) (h : Uses a c) (p : Params m) :
    a.closed (fresh p c) = (a.closed p).weaken := by
  have eq := h (fresh p c) (fun i => (p i).shift) Fin.elim0
    (fun i l => if_neg (Nat.ne_of_lt l))
  exact eq.trans (a.closed_natural p (fun i => Term.var i.succ)).symm

private theorem oneVar {m : Nat} : (Term.liftSubst (Fin.elim0 : Fin 0 → Term m)) =
    (fun _ => .var 0) := by
  funext i
  exact Fin.cases rfl (fun j => j.elim0) i

/-- A fresh counterinstance can be inserted in a rejected disjunction. -/
theorem generalize_disjunction {Γ : Theory} (j : Sent) (f : Form 1) (c : Nat)
    (unused : ∀ x, Γ x → Uses x c) (hj : Uses j c) (hf : Uses f c)
    (d : Conseq Γ (Form.disj j (Form.inst f (Expr.param c)))) :
    Conseq Γ (Form.disj j (Form.all f)) := by
  obtain ⟨xs,h,proof⟩ := d
  refine ⟨xs,h,fun m p => ?_⟩
  have ctx : xs.map (fun x => x.closed (fresh p c)) = (xs.map (fun x => x.closed p)).map Formula.weaken := by
    simp only [List.map_map,Function.comp_def]
    exact List.map_congr_left fun x mem => closed_fresh x (unused x (h x mem)) p
  have pr := proof (m+1) (fresh p c)
  change Deriv (xs.map _) ((j.closed (fresh p c)).disj (f.run (fresh p c) (fun _ => fresh p c c))) at pr
  have body := hf (fresh p c) (fun i => (p i).shift) (fun _ => fresh p c c)
    (fun i lt => if_neg (Nat.ne_of_lt lt))
  rw [ctx,closed_fresh j hj p,body] at pr
  simp only [fresh,if_pos rfl] at pr
  have gen := Deriv.allI pr
  change Deriv _ ((j.closed p).disj (.all (f.run _ (Term.liftSubst Fin.elim0))))
  rw [oneVar]
  exact gen.applySingle (Deriv.allDistributes _ _)

private noncomputable def listBound : List Sent → Nat
  | [] => 0
  | x :: xs => max x.support (listBound xs)

private theorem inBound {x : Sent} (mem : x ∈ xs) : x.support ≤ listBound xs := by
  induction xs with
  | nil => simp at mem
  | cons a xs ih =>
    rcases List.mem_cons.mp mem with rfl|h
    · exact Nat.le_max_left .. 
    · exact Nat.le_trans (ih h) (Nat.le_max_right ..)

namespace From
variable {Γ : Theory} {x y z : Sent}
theorem leftJoin : From Γ [x] (Form.disj x y) := direct fun _ _ => .orL .ident
theorem rightJoin : From Γ [y] (Form.disj x y) := direct fun _ _ => .orR .ident
theorem follow (a : From Γ Δ x) (b : From Γ [x] y) : From Γ Δ y := by
  have h := cut (Θ := []) a b
  rwa [List.append_nil] at h
end From

structure Stage (Γ : Theory) where
  accepted : List Sent
  rejected : Sent
  consistent : ¬ Conseq (fun x => Γ x ∨ x ∈ accepted) rejected

namespace Stage
def theory (s : Stage Γ) : Theory := fun x => Γ x ∨ x ∈ s.accepted

structure Later (s t : Stage Γ) : Prop where
  extendsTheory : ∀ x, s.theory x → t.theory x
  extendsRejection : From (fun _ => False) [s.rejected] t.rejected

theorem Later.refl (s : Stage Γ) : Later s s := ⟨fun _ => id,From.ident⟩
theorem Later.trans {s t u : Stage Γ} (h : Later s t) (k : Later t u) : Later s u :=
  ⟨fun x mem => k.extendsTheory x (h.extendsTheory x mem),h.extendsRejection.follow k.extendsRejection⟩

def accepts (s : Stage Γ) (x : Sent) := s.theory x
def rejects (s : Stage Γ) (x : Sent) := From (fun _ => False) [x] s.rejected

private def accept (s : Stage Γ) (x : Sent)
    (ok : ¬ Conseq (fun a => s.theory a ∨ a = x) s.rejected) : Stage Γ where
  accepted := x :: s.accepted
  rejected := s.rejected
  consistent d := ok (d.mono (fun a h => by
    rcases h with h|m
    · exact Or.inl (Or.inl h)
    · rcases List.mem_cons.mp m with eq|tail
      · exact Or.inr eq
      · exact Or.inl (Or.inr tail)))

private theorem accept_later (s : Stage Γ) (x : Sent) (ok) : Later s (accept s x ok) :=
  ⟨fun _ h => h.imp_right (List.mem_cons_of_mem _),From.ident⟩

private def reject (s : Stage Γ) (x : Sent) (bad : Conseq (fun a => s.theory a ∨ a = x) s.rejected) :
    Stage Γ where
  accepted := s.accepted
  rejected := Form.disj s.rejected x
  consistent joined := s.consistent (From.reject bad joined)

theorem decide (s : Stage Γ) (x : Sent) :
    ∃ t, Later s t ∧ (t.accepts x ∨ t.rejects x) := by
  classical
  by_cases bad : Conseq (fun a => s.theory a ∨ a = x) s.rejected
  · exact ⟨reject s x bad,⟨fun _ => id,From.leftJoin⟩,Or.inr From.rightJoin⟩
  · exact ⟨accept s x bad,accept_later s x bad,Or.inl (Or.inr (by simp [accept]))⟩

theorem witness (s : Stage Γ) (f : Form 1) (k : Nat) (bounded : ∀ x, Γ x → Uses x k) :
    ∃ t, Later s t ∧ (t.accepts (Form.all f) ∨ ∃ d : Tm 0, t.rejects (Form.inst f d)) := by
  classical
  let u := Form.all f
  by_cases bad : Conseq (fun a => s.theory a ∨ a = u) s.rejected
  · let r := reject s u bad
    let c := max (max k (listBound s.accepted)) (max r.rejected.support f.support)
    have unused x (hx : r.theory x) : Uses x c := by
      rcases hx with h|m
      · exact Uses.mono (bounded x h) (Nat.le_trans (Nat.le_max_left ..) (Nat.le_max_left ..))
      · exact Uses.mono (uses_support x) (Nat.le_trans (inBound (xs := s.accepted) m)
          (Nat.le_trans (Nat.le_max_right ..) (Nat.le_max_left ..)))
    let d : Tm 0 := Expr.param c
    have ok : ¬ Conseq r.theory (Form.disj r.rejected (Form.inst f d)) := by
      intro pr
      have gen := generalize_disjunction r.rejected f c unused
        (Uses.mono (uses_support _) (Nat.le_trans (Nat.le_max_left ..) (Nat.le_max_right ..)))
        (Uses.mono (uses_support _) (Nat.le_trans (Nat.le_max_right ..) (Nat.le_max_right ..))) pr
      exact r.consistent (gen.follow (From.orE From.ident From.rightJoin))
    let t : Stage Γ := ⟨s.accepted,Form.disj r.rejected (Form.inst f d),ok⟩
    exact ⟨t,⟨fun _ => id,From.leftJoin.follow From.leftJoin⟩,Or.inr ⟨d,From.rightJoin⟩⟩
  · exact ⟨accept s u bad,accept_later s u bad,Or.inl (Or.inr (by simp [accept,u]))⟩

theorem Later.accept {s t : Stage Γ} (l : Later s t) (h : s.accepts x) : t.accepts x :=
  l.extendsTheory _ h
theorem Later.reject {s t : Stage Γ} (l : Later s t) (h : s.rejects x) : t.rejects x :=
  h.follow l.extendsRejection

end Stage

private noncomputable def decode (n k : Nat) : Form n := by
  classical
  exact if h : ∃ a : Form n, a.code = k then h.choose else Form.bot

private theorem decode_code (a : Form n) : decode n a.code = a := by
  have h : ∃ b : Form n, b.code = a.code := ⟨a,rfl⟩
  simp only [decode,dif_pos h]
  exact Form.code_inj h.choose_spec

private theorem advance (s : Stage Γ) (k : Nat) (bounded : ∀ x, Γ x → Uses x k) (i : Nat) :
    ∃ t, s.Later t ∧ (t.accepts (decode 0 i) ∨ t.rejects (decode 0 i)) ∧
      (t.accepts (Form.all (decode 1 i)) ∨ ∃ d, t.rejects (Form.inst (decode 1 i) d)) := by
  obtain ⟨u,first,decision⟩ := s.decide (decode 0 i)
  obtain ⟨t,second,test⟩ := u.witness (decode 1 i) k bounded
  exact ⟨t,first.trans second,decision.imp second.accept second.reject,test⟩

/-- A closed prime theory with term counterinstances for omitted universals. -/
structure WitnessTheory where
  mem : Theory
  closed : ∀ x, Conseq mem x → mem x
  prime : ∀ a b, mem (Form.disj a b) → mem a ∨ mem b
  counterinstance : ∀ f, ¬ mem (Form.all f) → ∃ d, ¬ mem (Form.inst f d)

theorem witness_extension (Γ : Theory) (b : Sent) (k : Nat) (bounded : ∀ x, Γ x → Uses x k)
    (omitted : ¬ Conseq Γ b) :
    ∃ V : WitnessTheory, (∀ x, Γ x → V.mem x) ∧ ¬ V.mem b := by
  classical
  let start : Stage Γ := ⟨[],b,fun h => omitted (h.mono (by simp))⟩
  let chain : Nat → Stage Γ := Nat.rec start (fun i s => (advance s k bounded i).choose)
  have step (i : Nat) : (chain i).Later (chain (i+1)) ∧
      ((chain (i+1)).accepts (decode 0 i) ∨ (chain (i+1)).rejects (decode 0 i)) ∧
      ((chain (i+1)).accepts (Form.all (decode 1 i)) ∨ ∃ d, (chain (i+1)).rejects (Form.inst (decode 1 i) d)) :=
    (advance (chain i) k bounded i).choose_spec
  have later {i j : Nat} (h : i ≤ j) : (chain i).Later (chain j) := by
    induction h with
    | refl => exact Stage.Later.refl _
    | step _ ih => exact ih.trans (step _).1
  let mem : Theory := fun x => ∃ i, Conseq (chain i).theory x
  have accept {i x} (h : (chain i).accepts x) : mem x := ⟨i,From.axiomOf h⟩
  have reject {i x} (h : (chain i).rejects x) : ¬ mem x := by
    rintro ⟨j,pr⟩
    let t := max i j
    have r := (later (j := t) (Nat.le_max_left ..)).reject h
    exact (chain t).consistent ((pr.mono (later (Nat.le_max_right ..)).extendsTheory).follow
      (r.mono (fun _ h => h.elim)))
  have resolve (x : Sent) : mem x ∨ ∃ i, (chain i).rejects x := by
    have h := (step x.code).2.1
    rw [decode_code] at h
    exact h.imp (accept (i := x.code+1)) (fun r => ⟨x.code+1,r⟩)
  have finite (xs : List Sent) (h : ∀ x ∈ xs, mem x) :
      ∃ i, ∀ x ∈ xs, Conseq (chain i).theory x := by
    induction xs with
    | nil => exact ⟨0,by simp⟩
    | cons a xs ih =>
      obtain ⟨i,atI⟩ := h a (by simp)
      obtain ⟨j,atJ⟩ := ih (fun x m => h x (List.mem_cons_of_mem _ m))
      refine ⟨max i j,fun x m => ?_⟩
      rcases List.mem_cons.mp m with rfl | m
      · exact atI.mono (later (Nat.le_max_left ..)).extendsTheory
      · exact (atJ x m).mono (later (Nat.le_max_right ..)).extendsTheory
  refine ⟨⟨mem,?_,?_,?_⟩,fun x h => accept (i := 0) (Or.inl h),reject (i := 0) From.ident⟩
  · rintro x ⟨xs,h,pr⟩
    obtain ⟨i,common⟩ := finite xs h
    refine ⟨i,From.substituteAxioms (Γ := fun a => a ∈ xs) ?_ common⟩
    exact ⟨xs,fun _ => id,pr⟩
  · intro x y accepted
    apply Classical.byContradiction
    intro neither
    obtain ⟨i,rx⟩ := (resolve x).resolve_left (fun h => neither (Or.inl h))
    obtain ⟨j,ry⟩ := (resolve y).resolve_left (fun h => neither (Or.inr h))
    exact reject (From.orE ((later (Nat.le_max_left i j)).reject rx)
      ((later (Nat.le_max_right i j)).reject ry)) accepted
  · intro f omittedAll
    have h := (step f.code).2.2
    rw [decode_code] at h
    obtain ⟨d,r⟩ := h.resolve_left (fun yes => omittedAll (accept (i := f.code+1) yes))
    exact ⟨d,reject (i := f.code+1) r⟩

end CK.Henkin
