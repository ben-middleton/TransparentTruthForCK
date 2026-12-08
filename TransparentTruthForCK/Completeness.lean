import TransparentTruthForCK.QuantifierBounds
import TransparentTruthForCK.Soundness

namespace CK.Henkin

abbrev Individual := Tm 0

def termStructure : Arithmetic Individual where
  zero := Expr.plain Term.zero
  succ := Expr.unary Term.succ (fun _ _ => rfl)
  add := Expr.binary Term.add (fun _ _ _ => rfl)
  mul := Expr.binary Term.mul (fun _ _ _ => rfl)

theorem term_value (t : Term n) (ρ : Env Individual n) (p : Params m) :
    (t.eval termStructure ρ).closed p = t.subst (fun i => (ρ i).closed p) := by
  induction t <;> simp_all [Term.eval,Term.subst,termStructure,Expr.plain,Expr.unary,Expr.binary,Expr.closed] <;> rfl

def ground (a : Formula n) (ρ : Env Individual n) : Sent := (Expr.plain a).applyTerms ρ
def openBody (a : Formula (n+1)) (ρ : Env Individual n) : Form 1 :=
  (Expr.plain a).applyTerms (extend (Expr.variableAt 0) (fun i => (ρ i).constExpr))

theorem body_value (a : Formula (n+1)) (ρ : Env Individual n) (p : Params m) :
    (openBody a ρ).body p = a.subst (Term.liftSubst (fun i => (ρ i).closed p)) := by
  change a.subst _ = a.subst _
  congr 1
  funext i
  refine Fin.cases rfl (fun j => ?_) i
  change (ρ j).constExpr.run (fun i => (p i).shift) _ = ((ρ j).closed p).shift
  rw [Expr.const_run]
  exact ((ρ j).closed_natural p (fun i => Term.var i.succ)).symm

theorem body_instance (a : Formula (n+1)) (ρ : Env Individual n) (t : Individual) :
    (openBody a ρ).inst t = ground a (extend t ρ) := by
  apply Expr.ext_closed
  intro m p
  rw [← Form.body_inst,body_value]
  change (a.subst _).inst _ = a.subst _
  rw [Formula.inst,Formula.subst_comp]
  congr 1
  funext i
  exact Fin.cases rfl (fun j => Term.inst_shift ((ρ j).closed p) _) i

theorem ground_all (a : Formula (n+1)) (ρ : Env Individual n) :
    ground (.all a) ρ = (openBody a ρ).all := by
  apply Expr.ext_closed
  intro m p
  rw [Form.all_closed,body_value]
  rfl

theorem ground_ex (a : Formula (n+1)) (ρ : Env Individual n) :
    ground (.ex a) ρ = (openBody a ρ).ex := by
  apply Expr.ext_closed
  intro m p
  rw [Form.ex_closed,body_value]
  rfl

def groundAtom (id : Nat) (ts : List Individual) : Sent :=
  ground (Formula.atom id (List.ofFn (fun i : Fin ts.length => Term.var i))) ts.get

theorem ground_atom (id : Nat) (ts : List (Term n)) (ρ : Env Individual n) :
    groundAtom id (ts.map (Term.eval termStructure ρ)) = ground (.atom id ts) ρ := by
  apply Expr.ext_closed
  intro m p
  simp only [groundAtom,ground,Expr.closed,Expr.plain,Expr.applyTerms,Substitution.act,Formula.subst,
    Function.comp_def,Term.subst]
  congr 1
  apply List.ext_getElem
  · simp
  · intro i hi hj
    simp only [List.getElem_map,List.getElem_ofFn,Term.subst,List.get_eq_getElem]
    exact term_value _ ρ p

def groundEqual (t u : Individual) : Sent := ground (.equal (.var 0) (.var 1) : Formula 2)
  (Fin.cases t (fun _ => u))
def groundTruth (t : Individual) : Sent := ground (.truth (.var 0) : Formula 1) (fun _ => t)

namespace WitnessTheory
variable (V : WitnessTheory) {b : Sent} (miss : ¬ V.mem b)
noncomputable def interpretation : Interpretation Individual V.algebra.PrimeFilter where
  arith := termStructure
  pred p ts := (V.representation miss).ext (V.val (groundAtom p ts))
  eqRel t u := (V.representation miss).ext (V.val (groundEqual t u))
  tr t := (V.representation miss).ext (V.val (groundTruth t))

theorem truthLemma (a : Formula n) (ρ : Env Individual n) :
    eval (V.representation miss).frame (V.representation miss).topology (V.interpretation miss) a ρ =
    (V.representation miss).ext (V.val (ground a ρ)) := by
  let R := V.representation miss
  induction a with
  | atom p ts => exact congrArg (fun s => R.ext (V.val s)) (ground_atom p ts ρ)
  | equal t u =>
    apply congrArg (fun s => R.ext (V.val s))
    apply Expr.ext_closed
    intro m p
    change Formula.equal ((t.eval termStructure ρ).closed p) ((u.eval termStructure ρ).closed p) =
      Formula.equal (t.subst _) (u.subst _)
    rw [term_value,term_value]
    rfl
  | truth t =>
    apply congrArg (fun s => R.ext (V.val s))
    apply Expr.ext_closed
    intro m p
    exact congrArg Formula.truth (term_value t ρ p)
  | top => exact R.one.symm
  | bot => exact R.zero.symm
  | conj a c ih jh =>
    simp only [eval,ih,jh]
    refine (R.meet _ _).symm.trans ?_
    apply congrArg R.ext
    exact V.val_meet _ _
  | disj a c ih jh =>
    simp only [eval,ih,jh]
    refine (R.join _ _).symm.trans ?_
    apply congrArg R.ext
    exact V.val_join _ _
  | impl a c ih jh =>
    simp only [eval,ih,jh]
    refine (R.arrow _ _).symm.trans ?_
    apply congrArg R.ext
    exact V.val_arrow _ _
  | all a ih =>
    rw [ground_all,V.all_ext]
    exact congrArg _ (funext fun t => (ih (extend t ρ)).trans (congrArg (fun s => R.ext (V.val s)) (body_instance ..).symm))
  | ex a ih =>
    rw [ground_ex,V.ex_ext]
    exact congrArg _ (funext fun t => (ih (extend t ρ)).trans (congrArg (fun s => R.ext (V.val s)) (body_instance ..).symm))

noncomputable def model : Model Individual V.algebra.PrimeFilter :=
  Model.ofRegularFormulas (V.representation miss).frame (V.representation miss).topology
    (V.interpretation miss) ⟨termStructure.zero⟩ (fun a ρ => by
      rw [V.truthLemma miss]
      let R := V.representation miss
      exact ⟨R.up _,R.ext_open _,R.ext_closed _⟩)

theorem at_root (a : Formula n) (ρ : Env Individual n) :
    (V.model miss).value a ρ (V.model miss).frame.g ↔ V.mem (ground a ρ) := by
  change eval (V.representation miss).frame (V.representation miss).topology (V.interpretation miss) a ρ (V.representation miss).frame.g ↔ _
  rw [V.truthLemma,(V.representation miss).root,V.val_top]

end WitnessTheory

def names : Env Individual n := fun i => Expr.param i.val
private theorem ground_names (a : Formula n) (p : Params m) :
    (ground a names).closed p = a.subst (fun i => p i.val) := rfl

def namedTheory (Γ : Formula n → Prop) : Theory := fun x => ∃ a, Γ a ∧ x = ground a names

theorem conservative {Γ : Formula n → Prop} {b : Formula n}
    (pr : Conseq (namedTheory Γ) (ground b names)) : Entails Γ b := by
  obtain ⟨xs,h,d⟩ := pr
  let p : Params n := fun i => if l : i < n then .var ⟨i,l⟩ else .zero
  have restore (a : Formula n) : (ground a names).closed p = a := by
    rw [ground_names]
    have eq : (fun i : Fin n => p i.val) = Term.var := funext fun i => dif_pos i.isLt
    rw [eq,Formula.subst_vars]
  refine ⟨xs.map (fun x => x.closed p),?_,?_⟩
  · intro a ha
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ha
    obtain ⟨a,mem,rfl⟩ := h x hx
    rwa [restore]
  · rw [← restore b]
    exact d n p

theorem countermodel {Γ : Formula n → Prop} {b : Formula n} (miss : ¬ Entails Γ b) :
    ∃ (W : Type) (M : Model Individual W) (ρ : Env Individual n),
      (∀ a, Γ a → M.value a ρ M.frame.g) ∧ ¬ M.value b ρ M.frame.g := by
  obtain ⟨V,includeΓ,excluded⟩ := witness_extension (namedTheory Γ) (ground b names) n
    (fun x ⟨a,_,eq⟩ => by
      subst x
      intro p q v agree
      change a.subst (fun i => p i.val) = a.subst (fun i => q i.val)
      exact congrArg (fun s => a.subst s) (funext fun i => agree i.val i.isLt))
    (fun h => miss (conservative h))
  exact ⟨_,V.model excluded,names,fun a h => (V.at_root excluded a names).mpr (includeΓ _ ⟨a,h,rfl⟩),
    fun yes => excluded ((V.at_root excluded b names).mp yes)⟩

end Henkin

/-- External CK consequence, for arbitrary premise sets and open formulas,
is exactly truth preservation at the root of all neighborhood models. -/
theorem neighborhood_completeness {Γ : Formula n → Prop} {b : Formula n} :
    Entails Γ b ↔ ∀ (D W : Type) (M : Model D W) (ρ : Env D n),
      (∀ a, Γ a → M.value a ρ M.frame.g) → M.value b ρ M.frame.g := by
  constructor
  · exact fun proof _ _ M ρ => M.entails_sound proof ρ
  · intro valid
    apply Classical.byContradiction
    intro miss
    obtain ⟨_,M,ρ,yes,no⟩ := Henkin.countermodel miss
    exact no (valid _ _ M ρ yes)

end CK
