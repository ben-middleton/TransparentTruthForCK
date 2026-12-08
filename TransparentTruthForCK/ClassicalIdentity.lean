import TransparentTruthForCK.ArithmeticCongruence
import TransparentTruthForCK.ClassicalFragment

namespace CK
namespace EqualityAxiom
variable (M : Model D W) (h : ∀ s, EqualityAxiom s → M.value s Fin.elim0 M.frame.g)

def setoid : Setoid D where
  r := PA.Rel M
  iseqv := ⟨PA.rel_refl M h,PA.rel_symm M h,PA.rel_trans M h⟩
abbrev Carrier := Quotient (setoid M h)
def embed (d : D) : Carrier M h := Quotient.mk _ d
noncomputable def rep (d : Carrier M h) : D := (Quotient.exists_rep d).choose
theorem repr_eq (d : Carrier M h) : embed M h (rep M h d) = d := (Quotient.exists_rep d).choose_spec
theorem repr_related (d : D) : PA.Rel M (rep M h (embed M h d)) d :=
  Quotient.exact (s := setoid M h) (repr_eq M h _)

private def update (ρ : Env D n) (i : Fin n) (d : D) : Env D n :=
  fun j => if j = i then d else ρ j

include h in
private theorem change_one (a : Formula n) (ρ : Env D n) (i : Fin n) (d : D) (r : PA.Rel M (ρ i) d) :
    M.value a ρ = M.value a (update ρ i d) := by
  let σ : Fin n → Term (n+1) := fun j => if j = i then .var 0 else .var j.succ
  have evalAt z : M.value (a.subst σ) (extend z ρ) = M.value a (update ρ i z) := by
    rw [Model.value,eval_subst]
    apply congrArg; funext j; by_cases e : j = i <;> simp [σ,update,e,Term.eval,extend]
  have start : update ρ i (ρ i) = ρ := funext fun j => by by_cases e : j = i <;> simp [update,e]
  have l := PA.substitutive M h r (a.subst σ) ρ
  have k := PA.substitutive M h (PA.rel_symm M h r) (a.subst σ) ρ
  rw [evalAt,evalAt,start] at l k
  exact region_ext fun w => ⟨l w,k w⟩

include h in
theorem value_congr (a : Formula n) (ρ τ : Env D n) (r : ∀ i, PA.Rel M (ρ i) (τ i)) :
    M.value a ρ = M.value a τ := by
  let v (k : Nat) (i : Fin n) := if i.val < k then τ i else ρ i
  have chain (k : Nat) (bound : k ≤ n) : M.value a ρ = M.value a (v k) := by
    induction k with
    | zero => simp [v]
    | succ k ih =>
      let i : Fin n := ⟨k,by omega⟩
      have step := change_one M h a (v k) i (τ i) (by simpa [v,i] using r i)
      have eq : update (v k) i (τ i) = v (k+1) := by
        funext j; by_cases e : j = i
        · subst j; simp [update,v,i]
        · have ne : j.val ≠ k := fun hv => e (Fin.ext hv)
          simp only [update,if_neg e,v]
          by_cases lt : j.val < k <;> simp [lt,show (j.val < k+1) ↔ j.val < k by omega]
      exact (ih (by omega)).trans (eq ▸ step)
  have eq : v n = τ := funext fun i => if_pos i.isLt
  exact eq ▸ chain n (Nat.le_refl n)

noncomputable def quotientStructure : ClassicalStructure (Carrier M h) where
  arith := {
    zero := embed M h M.arith.zero
    succ := Quotient.lift (fun x => embed M h (M.arith.succ x)) (fun _ _ r => Quotient.sound (s := setoid M h) (PA.succ_congr M h r))
    add := fun x y => Quotient.liftOn₂ x y (fun a b => embed M h (M.arith.add a b))
      (fun _ _ _ _ r s => Quotient.sound (s := setoid M h) (PA.add_congr M h r s))
    mul := fun x y => Quotient.liftOn₂ x y (fun a b => embed M h (M.arith.mul a b))
      (fun _ _ _ _ r s => Quotient.sound (s := setoid M h) (PA.mul_congr M h r s)) }
  pred p ts := M.pred p (ts.map (rep M h)) M.frame.g
  equality := (· = ·)
  truth d := M.tr (rep M h d) M.frame.g

private theorem term_value (t : Term n) (ρ : Env D n) :
    t.eval (quotientStructure M h).arith (fun i => embed M h (ρ i)) = embed M h (t.eval M.arith ρ) := by
  induction t <;> simp only [Term.eval, *] <;> rfl

private theorem atomicTuple (id : Nat) (ts : List D) (f : D → D) :
    M.value (PredicateLetter.atom (.symbol id ts.length)) (fun i => f (ts.get i)) = M.pred id (ts.map f) := by
  apply congrArg (M.pred id)
  apply List.ext_getElem
  · simp
  · intro i hi hj; simp [Term.eval]

theorem quotient_value (a : Formula n) (ρ : Env D n) :
    (quotientStructure M h).holds a (fun i => embed M h (ρ i)) ↔ M.atRoot.holds a ρ := by
  let S := quotientStructure M h
  induction a with
  | atom p ts =>
    let ds := ts.map (Term.eval M.arith ρ)
    have eq := value_congr M h (PredicateLetter.atom (.symbol p ds.length))
      (fun i => rep M h (embed M h (ds.get i))) (fun i => id (ds.get i)) (fun i => repr_related ..)
    rw [atomicTuple M p ds (fun d => rep M h (embed M h d)),atomicTuple M p ds id] at eq
    simp only [List.map_id_fun,List.map_id] at eq
    change M.pred p _ M.frame.g ↔ M.pred p ds M.frame.g
    simp only [List.map_map,Function.comp_def,term_value,ds] at *
    exact Iff.of_eq (congrFun eq M.frame.g)
  | truth t =>
    change M.tr (rep M h _) _ ↔ _
    rw [term_value]
    exact Iff.of_eq (congrFun (value_congr M h (.truth (.var 0) : Formula 1) (fun _ => _) (fun _ => _)
      (fun _ => repr_related M h (t.eval M.arith ρ))) M.frame.g)
  | equal t u =>
    change (_ = _) ↔ PA.Rel M _ _
    simp only [term_value]; exact ⟨Quotient.exact (s := setoid M h),Quotient.sound (s := setoid M h)⟩
  | top | bot => rfl
  | conj _ _ l r => exact and_congr (l _) (r _)
  | disj _ _ l r => exact or_congr (l _) (r _)
  | impl _ _ l r => exact imp_congr (l _) (r _)
  | all a ih =>
    have eq (d : D) : extend (embed M h d) (fun i => embed M h (ρ i)) = (fun i => embed M h (extend d ρ i)) :=
      funext fun i => Fin.cases rfl (fun _ => rfl) i
    constructor
    · intro yes d; exact (ih _).mp (eq d ▸ yes (embed M h d))
    · intro yes q; induction q using Quotient.ind with
      | _ d => rw [show Quotient.mk _ d = embed M h d from rfl,eq]; exact (ih _).mpr (yes d)
  | ex a ih =>
    have eq (d : D) : extend (embed M h d) (fun i => embed M h (ρ i)) = (fun i => embed M h (extend d ρ i)) :=
      funext fun i => Fin.cases rfl (fun _ => rfl) i
    constructor
    · rintro ⟨⟨d⟩,yes⟩; exact ⟨d,(ih _).mp (eq d ▸ yes)⟩
    · rintro ⟨d,yes⟩; exact ⟨embed M h d,(eq d).symm ▸ (ih _).mpr yes⟩

theorem valid_identity (S : ClassicalStructure D) (nd : Nonempty D) (identity : ∀ x y, S.equality x y ↔ x = y)
    {a : Sentence} (ax : EqualityAxiom a) : (S.model nd).value a Fin.elim0 (S.model nd).frame.g := by
  cases ax with
  | refl t =>
    apply (root_universalClosure ..).mpr
    intro ρ; exact (identity ..).mpr rfl
  | decision =>
    apply (root_universalClosure ..).mpr; intro ρ
    rw [S.truthLemma]; exact Classical.em _
  | subst f t u =>
    apply (root_universalClosure ..).mpr; intro ρ
    intro _ _ _ h _ _ _ yes
    have eq := (identity ..).mp h
    simpa only [Model.value,eval_inst,eq] using yes

end EqualityAxiom

/-- With the equality axioms and the decision axioms for the selected predicates,
CK consequence agrees with classical consequence with identity in that sublanguage.
The proof quotients the individual domain by the equality relation at the root. -/
theorem classical_identity {use : PredicateLetter → Prop} {Γ : Formula n → Prop} {b : Formula n}
    (prem : ∀ a, Γ a → a.usesOnly use) (goal : b.usesOnly use) :
    Entails (fun a => Γ a ∨ (∃ p, use p ∧ a = reopen p.decision) ∨ ∃ s, EqualityAxiom s ∧ a = reopen s) b ↔
    ∀ (D : Type) (_ : Nonempty D) (S : ClassicalStructure D) (_ : ∀ x y, S.equality x y ↔ x = y) (ρ : Env D n),
      (∀ a, Γ a → S.holds a ρ) → S.holds b ρ := by
  constructor
  · intro pr D nd S ident ρ yes
    have sem := (S.model nd).entails_sound pr ρ
    rw [S.truthLemma] at sem
    apply sem
    rintro a (ha|⟨p,_,rfl⟩|⟨s,ax,rfl⟩)
    · rw [S.truthLemma]; exact yes a ha
    · rw [value_reopen]
      apply (root_universalClosure ..).mpr
      intro v; rw [S.truthLemma]; exact Classical.em _
    · rw [value_reopen]; exact EqualityAxiom.valid_identity S nd ident ax
  · intro valid
    apply neighborhood_completeness.mpr
    intro D W M ρ yes
    have eqs s (ax : EqualityAxiom s) : M.value s Fin.elim0 M.frame.g := by
      rw [← value_reopen M s ρ]; exact yes _ (Or.inr (Or.inr ⟨s,ax,rfl⟩))
    have dec p (on : use p) : M.value (PredicateLetter.decision p) Fin.elim0 M.frame.g := by
      rw [← value_reopen M _ ρ]; exact yes _ (Or.inr (Or.inl ⟨p,on,rfl⟩))
    let S := EqualityAxiom.quotientStructure M eqs
    have q := valid _ (M.inhabit.elim fun d => ⟨EqualityAxiom.embed M eqs d⟩) S
      (fun _ _ => Iff.rfl) (fun i => EqualityAxiom.embed M eqs (ρ i)) (fun a ha => by
        apply (EqualityAxiom.quotient_value M eqs a ρ).mpr
        have h := yes _ (Or.inl ha)
        rwa [decided_value M use dec a ρ (prem a ha)] at h)
    rw [decided_value M use dec b ρ goal]
    exact (EqualityAxiom.quotient_value M eqs b ρ).mp q

private theorem arithmetic_closure (a : Formula n) (h : a.IsArithmetic) : a.universalClosure.IsArithmetic := by
  induction n with
  | zero => exact h
  | succ _ ih => exact ih (.all a) h

private theorem PA.arithmetic_or_equality {a : Sentence} (ax : PA a) : a.IsArithmetic ∨ EqualityAxiom a := by
  cases ax with
  | refl t => exact Or.inr (.refl t)
  | subst f t u => exact Or.inr (.subst f t u)
  | decision => exact Or.inr .decision
  | induction h =>
    apply Or.inl; apply arithmetic_closure
    exact ⟨⟨Formula.arithmetic_subst h _,h,Formula.arithmetic_subst h _⟩,h⟩
  | succNonzero => exact Or.inl (arithmetic_closure _ ⟨trivial,trivial⟩)
  | succInj => exact Or.inl (arithmetic_closure _ ⟨trivial,trivial⟩)
  | addZero | addSucc | mulZero | mulSucc => exact Or.inl (arithmetic_closure _ trivial)

private theorem only_equality {a : Formula n} (arith : a.IsArithmetic) : a.usesOnly (· = .equality) := by
  induction a <;> simp_all [Formula.usesOnly,Formula.IsArithmetic]

/-- Over arithmetic sentences the external PA theory recovers classical PA
with genuine identity in every model. -/
theorem PA.classical_consequences {b : Sentence} (arith : b.IsArithmetic) :
    Entails PA b ↔ ∀ (D : Type) (_ : Nonempty D) (S : ClassicalStructure D)
      (_ : ∀ x y, S.equality x y ↔ x = y), (∀ a, PA a → S.holds a Fin.elim0) → S.holds b Fin.elim0 := by
  constructor
  · intro pr D nd S _ pa
    have h := (S.model nd).entails_sound pr Fin.elim0 (fun a ax => by rw [S.truthLemma]; exact pa a ax)
    rwa [S.truthLemma] at h
  · intro valid
    let Γ := fun a : Sentence => PA a ∧ a.IsArithmetic
    have q := classical_identity (Γ := Γ) (fun _ h => only_equality h.2) (only_equality arith)
    apply Entails.mono (Γ := _) (Γ' := PA) (q.mpr ?_)
    · intro a h
      have closed (s : Sentence) : reopen (n := 0) s = s := by
        unfold reopen
        rw [show (Fin.elim0 : Fin 0 → Term 0) = Term.var from funext fun i => i.elim0,Formula.subst_vars]
      rcases h with h|⟨p,rfl,rfl⟩|⟨s,ax,rfl⟩
      · exact h.1
      · rw [closed]; exact PA.decision
      · rw [closed]; exact ax.inPA
    · intro D nd S ident ρ hy
      have empty : ρ = Fin.elim0 := funext fun i => i.elim0
      subst ρ
      apply valid D nd S ident
      intro a pa
      rcases pa.arithmetic_or_equality with ar|ax
      · exact hy a ⟨pa,ar⟩
      · have e := EqualityAxiom.valid_identity S nd ident ax
        rwa [S.truthLemma] at e

end CK
