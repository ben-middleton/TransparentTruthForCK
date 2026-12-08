import TransparentTruthForCK.Completeness
import TransparentTruthForCK.Pointwise

namespace CK

inductive PredicateLetter where
  | symbol (id arity : Nat)
  | equality
  | truth

namespace PredicateLetter
def arity : PredicateLetter → Nat
  | .symbol _ n => n
  | .equality => 2
  | .truth => 1
def atom : (p : PredicateLetter) → Formula p.arity
  | .symbol id n => .atom id (List.ofFn (fun i : Fin n => Term.var i))
  | .equality => (.equal (.var 1) (.var 0) : Formula 2)
  | .truth => (.truth (.var 0) : Formula 1)
def decision (p : PredicateLetter) : Sentence := (p.atom.disj p.atom.neg).universalClosure
end PredicateLetter

def Formula.usesOnly (use : PredicateLetter → Prop) : Formula n → Prop
  | .atom id ts => use (.symbol id ts.length)
  | .equal .. => use .equality
  | .truth _ => use .truth
  | .bot | .top => True
  | .conj a b | .disj a b | .impl a b => a.usesOnly use ∧ b.usesOnly use
  | .all a | .ex a => a.usesOnly use

structure ClassicalStructure (D : Type) where
  arith : Arithmetic D
  pred : Nat → List D → Prop
  equality : D → D → Prop
  truth : D → Prop

namespace ClassicalStructure
def holds (S : ClassicalStructure D) : Formula n → Env D n → Prop
  | .atom p ts,ρ => S.pred p (ts.map (Term.eval S.arith ρ))
  | .equal t u,ρ => S.equality (t.eval S.arith ρ) (u.eval S.arith ρ)
  | .truth t,ρ => S.truth (t.eval S.arith ρ)
  | .top,_ => True
  | .bot,_ => False
  | .conj a b,ρ => S.holds a ρ ∧ S.holds b ρ
  | .disj a b,ρ => S.holds a ρ ∨ S.holds b ρ
  | .impl a b,ρ => S.holds a ρ → S.holds b ρ
  | .all a,ρ => ∀ d, S.holds a (extend d ρ)
  | .ex a,ρ => ∃ d, S.holds a (extend d ρ)
end ClassicalStructure

def Model.atRoot (M : Model D W) : ClassicalStructure D where
  arith := M.arith
  pred p ts := M.pred p ts M.frame.g
  equality t u := M.eqRel t u M.frame.g
  truth t := M.tr t M.frame.g

private theorem decided_atom (M : Model D W) (a : Formula n) (ρ : Env D n)
    (h : M.value (a.disj a.neg) ρ M.frame.g) :
    M.value a ρ = constantRegion (M.value a ρ M.frame.g) := by
  apply region_ext; intro w
  rcases h with yes|no
  · exact ⟨fun _ => yes,fun _ => M.up a ρ (M.frame.least _) yes⟩
  · have absent := (M.frame.root_arrow (M.up .bot ρ)).mp no
    exact ⟨fun h => (absent w h).elim,fun h => (absent _ h).elim⟩

theorem decided_value (M : Model D W) (use : PredicateLetter → Prop)
    (decisions : ∀ p, use p → M.value p.decision Fin.elim0 M.frame.g)
    (a : Formula n) (ρ : Env D n) (allowed : a.usesOnly use) :
    M.value a ρ = constantRegion (M.atRoot.holds a ρ) := by
  have atomic (p : PredicateLetter) (h : use p) (v : Env D p.arity) :=
    decided_atom M p.atom v ((root_universalClosure M _).mp (decisions p h) v)
  induction a with
  | atom id ts =>
    let v (i : Fin ts.length) := (ts.get i).eval M.arith ρ
    have h := atomic (.symbol id ts.length) allowed v
    have args : (List.ofFn (fun i : Fin ts.length => Term.var i)).map (Term.eval M.arith v) =
        ts.map (Term.eval M.arith ρ) := by
      apply List.ext_getElem
      · simp
      · intro i hi hj; simp [Term.eval,v]
    change M.pred id _ = constantRegion (M.pred id _ M.frame.g) at h
    rw [args] at h; exact h
  | equal t u => exact atomic .equality allowed (Fin.cases (u.eval M.arith ρ) (fun _ => t.eval M.arith ρ))
  | truth t => exact atomic .truth allowed (fun _ => t.eval M.arith ρ)
  | bot | top => rfl
  | conj a b l r => simp only [Model.value,eval] at *; rw [l _ allowed.1,r _ allowed.2]; rfl
  | disj a b l r => simp only [Model.value,eval] at *; rw [l _ allowed.1,r _ allowed.2]; rfl
  | impl a b l r => simp only [Model.value,eval] at *; rw [l _ allowed.1,r _ allowed.2]; exact M.frame.arrow_constant .. 
  | all a ih =>
    change allRegion _ _ = _
    exact (congrArg (allRegion M.topology) (funext fun d => ih (extend d ρ) allowed)).trans (M.topology.all_constant _)
  | ex a ih =>
    change exRegion _ _ = _
    exact (congrArg (exRegion M.topology) (funext fun d => ih (extend d ρ) allowed)).trans (M.topology.ex_constant _)

def oneWorld : Frame Unit where
  le _ _ := True
  g := ()
  star := id
  edge _ _ _ := True
  refl _ := trivial
  trans _ _ := trivial
  antisymm _ _ := Subsingleton.elim .. 
  least _ := trivial
  invol _ := rfl
  reverse _ := trivial
  unit := Iff.rfl
  swap _ := trivial
  rotate _ := trivial
  mono _ _ _ _ := trivial
  assoc := ⟨fun _ => ⟨(),trivial,trivial⟩,fun _ => ⟨(),trivial,trivial⟩⟩

def ClassicalStructure.model (S : ClassicalStructure D) (nd : Nonempty D) : Model D Unit :=
  Model.pointwise oneWorld
    ⟨S.arith,fun p ts => constantRegion (S.pred p ts),fun t u => constantRegion (S.equality t u),
      fun t => constantRegion (S.truth t)⟩ nd (fun _ _ _ _ _ => id) (fun _ _ _ _ _ => id) (fun _ _ _ _ => id)

theorem ClassicalStructure.truthLemma (S : ClassicalStructure D) (nd : Nonempty D) (a : Formula n) (ρ : Env D n) :
    (S.model nd).value a ρ = constantRegion (S.holds a ρ) := by
  induction a with
  | atom | equal | truth | bot | top => rfl
  | conj a b l r => simp only [Model.value,eval] at *; rw [l,r]; rfl
  | disj a b l r => simp only [Model.value,eval] at *; rw [l,r]; rfl
  | impl a b l r => simp only [Model.value,eval] at *; rw [l,r]; exact oneWorld.arrow_constant .. 
  | all a ih => exact (congrArg (allRegion _) (funext fun d => ih (extend d ρ))).trans ((S.model nd).topology.all_constant _)
  | ex a ih => exact (congrArg (exRegion _) (funext fun d => ih (extend d ρ))).trans ((S.model nd).topology.ex_constant _)

def reopen (s : Sentence) : Formula n := s.subst Fin.elim0
theorem value_reopen (M : Model D W) (s : Sentence) (ρ : Env D n) :
    M.value (reopen s) ρ = M.value s Fin.elim0 :=
  (eval_subst ..).trans (congrArg (M.value s) (funext fun i => i.elim0))

/-- Decision axioms recover classical first-order consequence in any selected
predicate sublanguage. As in pure CK, equality here is a predicate. -/
theorem classical_fragment {use : PredicateLetter → Prop} {Γ : Formula n → Prop} {b : Formula n}
    (prem : ∀ a, Γ a → a.usesOnly use) (goal : b.usesOnly use) :
    Entails (fun a => Γ a ∨ ∃ p, use p ∧ a = reopen p.decision) b ↔
    ∀ (D : Type) (_ : Nonempty D) (S : ClassicalStructure D) (ρ : Env D n),
      (∀ a, Γ a → S.holds a ρ) → S.holds b ρ := by
  constructor
  · intro deriv D nd S ρ yes
    have sem := (S.model nd).entails_sound deriv ρ
    rw [S.truthLemma] at sem
    apply sem
    rintro a (ha|⟨p,_,rfl⟩)
    · rw [S.truthLemma]; exact yes a ha
    · rw [value_reopen]
      apply (root_universalClosure _ _).mpr
      intro v; rw [S.truthLemma]
      exact Classical.em _
  · intro classicalValid
    apply neighborhood_completeness.mpr
    intro D W M ρ yes
    have dec (p : PredicateLetter) (h : use p) : M.value p.decision Fin.elim0 M.frame.g := by
      rw [← value_reopen M p.decision ρ]
      exact yes _ (Or.inr ⟨_,h,rfl⟩)
    rw [decided_value M use dec b ρ goal]
    apply classicalValid D M.inhabit M.atRoot ρ
    intro a ha
    have h := yes _ (Or.inl ha)
    rwa [decided_value M use dec a ρ (prem a ha)] at h

end CK
