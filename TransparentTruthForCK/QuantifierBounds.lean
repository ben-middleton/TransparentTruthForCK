import TransparentTruthForCK.Lindenbaum

namespace CK.Henkin

theorem Expr.const_run {α : Nat → Type} [Substitution α] (a : Expr α 0) (p : Params m)
    (v : Env (Term m) n) : (a.constExpr).run p v = a.closed p :=
  congrArg (a.run p) (funext (fun i => i.elim0))

theorem Expr.ext_closed {α : Nat → Type} [Substitution α] {a b : Expr α 0}
    (h : ∀ m (p : Params m), a.closed p = b.closed p) : a = b := by
  apply Expr.ext
  intro m p v
  have eq : v = Fin.elim0 := funext fun i => i.elim0
  subst v
  exact h m p

namespace Form
def body (f : Form 1) (p : Params m) := f.run (fun i => (p i).shift) (fun _ => .var 0)
theorem all_closed (f : Form 1) (p : Params m) : f.all.closed p = Formula.all (f.body p) := by
  change Formula.all (f.run _ _) = _
  congr 2
  funext i
  exact Fin.cases rfl (fun j => j.elim0) i
theorem ex_closed (f : Form 1) (p : Params m) : f.ex.closed p = Formula.ex (f.body p) := by
  change Formula.ex (f.run _ _) = _
  congr 2
  funext i
  exact Fin.cases rfl (fun j => j.elim0) i

theorem body_inst (f : Form 1) (p : Params m) (t : Tm 0) :
    (f.body p).inst (t.closed p) = (f.inst t).closed p := by
  change Substitution.act (Fin.cases (t.closed p) Term.var) (f.run _ _) = _
  rw [f.naturality]
  simp only [Term.inst_shift]
  rfl

theorem const_body (h : Sent) (p : Params m) : (Form.body h.constExpr p) = (h.closed p).weaken := by
  change (h.constExpr).run _ _ = _
  rw [Expr.const_run]
  exact (h.closed_natural p (fun i => Term.var i.succ)).symm

theorem inst_left (op : ∀ {m}, Formula m → Formula m → Formula m) (nat law : _)
    (h : Sent) (f : Form 1) (t : Tm 0) :
    inst (Expr.binary op nat h.constExpr f) t = Expr.binary op law h (f.inst t) := by
  apply Expr.ext_closed
  intro m p
  change op (h.constExpr.run p _) _ = op (h.closed p) _
  rw [Expr.const_run]
  rfl

theorem inst_right (f : Form 1) (h : Sent) (t : Tm 0) :
    (Form.impl f h.constExpr).inst t = Form.impl (f.inst t) h := by
  apply Expr.ext_closed
  intro m p
  change Formula.impl _ (h.constExpr.run p _) = Formula.impl _ (h.closed p)
  rw [Expr.const_run]
  rfl

end Form

namespace WitnessTheory
variable (V : WitnessTheory)

theorem all_intro (f : Form 1) (instances : ∀ t, V.mem (f.inst t)) : V.mem f.all :=
  Classical.byContradiction fun miss => by
    obtain ⟨d,no⟩ := V.counterinstance f miss
    exact no (instances d)

theorem all_bound (f : Form 1) (t : Tm 0) : From V.mem [f.all] (f.inst t) :=
  From.direct fun m p => by
    simp only [List.map_cons,List.map_nil,Form.all_closed,← Form.body_inst]
    exact Deriv.allE .ident _

theorem ex_bound (f : Form 1) (t : Tm 0) : From V.mem [f.inst t] f.ex :=
  From.direct fun m p => by
    simp only [List.map_cons,List.map_nil,Form.ex_closed,← Form.body_inst]
    exact Deriv.exI _ .ident

theorem all_glb (h : Sent) (f : Form 1) (bounds : ∀ t, From V.mem [h] (f.inst t)) :
    From V.mem [h] f.all := by
  let body := Form.impl h.constExpr f
  have all := V.all_intro body (fun t => by
    rw [show body.inst t = Form.impl h (f.inst t) from Form.inst_left Formula.impl _ _ h f t]
    exact V.compare.mp (bounds t))
  apply V.compare.mpr
  apply V.closed _
  apply (From.axiomOf all).follow
  apply From.direct
  intro m p
  simp only [List.map_cons,List.map_nil,Form.all_closed]
  change Deriv _ ((h.closed p).impl (f.all.closed p))
  rw [Form.all_closed]
  change Deriv [Formula.all (((Form.body h.constExpr p)).impl (f.body p))]
    ((h.closed p).impl (.all (f.body p)))
  rw [Form.const_body]
  exact Deriv.shiftAll .. 

theorem ex_lub (h : Sent) (f : Form 1) (bounds : ∀ t, From V.mem [f.inst t] h) :
    From V.mem [f.ex] h := by
  let body := Form.impl f h.constExpr
  have all := V.all_intro body (fun t => by
    rw [Form.inst_right]
    exact V.compare.mp (bounds t))
  apply V.compare.mpr
  apply V.closed _
  apply (From.axiomOf all).follow
  apply From.direct
  intro m p
  simp only [List.map_cons,List.map_nil,Form.all_closed]
  change Deriv _ ((f.ex.closed p).impl (h.closed p))
  rw [Form.ex_closed]
  change Deriv [Formula.all ((f.body p).impl ((Form.body h.constExpr p)))]
    ((Formula.ex (f.body p)).impl (h.closed p))
  rw [Form.const_body]
  exact Deriv.shiftEx .. 

theorem ex_distrib (p q : Sent) (f : Form 1) (h : ∀ t, From V.mem [Form.conj p (f.inst t)] q) :
    From V.mem [Form.conj p f.ex] q := by
  let b := Form.conj p.constExpr f
  have lub := V.ex_lub q b (fun t => by
    rw [show b.inst t = Form.conj p (f.inst t) from Form.inst_left Formula.conj _ _ p f t]
    exact h t)
  apply From.follow _ lub
  apply From.direct
  intro m s
  change Deriv [(p.closed s).conj (f.ex.closed s)] (b.ex.closed s)
  rw [Form.ex_closed,Form.ex_closed]
  change Deriv _ (.ex (((Form.body p.constExpr s)).conj (f.body s)))
  rw [Form.const_body]
  exact .exDistrib .ident

theorem all_distrib (p q : Sent) (f : Form 1) (h : ∀ t, From V.mem [p] (Form.disj q (f.inst t))) :
    From V.mem [p] (Form.disj q f.all) := by
  let b := Form.disj q.constExpr f
  have glb := V.all_glb p b (fun t => by
    rw [show b.inst t = Form.disj q (f.inst t) from Form.inst_left Formula.disj _ _ q f t]
    exact h t)
  apply glb.follow
  apply From.direct
  intro m s
  change Deriv [b.all.closed s] ((q.closed s).disj (f.all.closed s))
  rw [Form.all_closed,Form.all_closed]
  change Deriv [Formula.all (((Form.body q.constExpr s)).disj (f.body s))] _
  rw [Form.const_body]
  exact Deriv.allDistributes ..

variable {b : Sent} (miss : ¬ V.mem b)
noncomputable abbrev representation := ResiduatedLattice.PrimeFilter.representation (V.frameLaws miss)

theorem ex_ext (f : Form 1) : (V.representation miss).ext (V.val f.ex) =
    exRegion (V.representation miss).topology (fun t => (V.representation miss).ext (V.val (f.inst t))) := by
  apply FinitaryRepresentation.distributive_join_ext
  · exact V.ex_bound f
  · rintro ⟨p⟩ ⟨q⟩ h
    change V.algebra.le (V.algebra.meet (V.val p) (V.val f.ex)) (V.val q)
    rw [V.val_meet]
    apply V.ex_distrib
    intro t
    have ht := h t
    change V.algebra.le (V.algebra.meet (V.val p) (V.val (f.inst t))) (V.val q) at ht
    rwa [V.val_meet] at ht

theorem all_ext (f : Form 1) : (V.representation miss).ext (V.val f.all) =
    allRegion (V.representation miss).topology (fun t => (V.representation miss).ext (V.val (f.inst t))) := by
  apply FinitaryRepresentation.distributive_meet_ext
  · exact V.all_bound f
  · rintro ⟨p⟩ ⟨q⟩ h
    change V.algebra.le (V.val p) (V.algebra.join (V.val q) (V.val f.all))
    rw [V.val_join]
    apply V.all_distrib
    intro t
    have ht := h t
    change V.algebra.le (V.val p) (V.algebra.join (V.val q) (V.val (f.inst t))) at ht
    rwa [V.val_join] at ht

end WitnessTheory
end CK.Henkin
