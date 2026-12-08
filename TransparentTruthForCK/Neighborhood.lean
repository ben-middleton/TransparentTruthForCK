import TransparentTruthForCK.Frame
import TransparentTruthForCK.Syntax

namespace CK
structure Topology (W : Type) where
  IsOpen : Region W → Prop
  full_open : IsOpen full
  inter_open : ∀ {A B}, IsOpen A → IsOpen B → IsOpen (inter A B)
  union_open : ∀ (S : Region W → Prop), (∀ A, S A → IsOpen A) →
    IsOpen (fun w => ∃ A, S A ∧ A w)

namespace Topology
variable (T : Topology W)
def Closed (A : Region W) := T.IsOpen (fun w => ¬ A w)
def interior (A : Region W) : Region W := fun w => ∃ U, T.IsOpen U ∧ U w ∧ Sub U A
def closure (A : Region W) : Region W := fun w =>
  ∀ U, T.IsOpen U → U w → ∃ v, U v ∧ A v

theorem interior_sub (A : Region W) : Sub (T.interior A) A := by
  rintro w ⟨_,_,hw,sub⟩; exact sub w hw
theorem sub_interior {U A : Region W} (op : T.IsOpen U) (h : Sub U A) :
    Sub U (T.interior A) := fun _ hu => ⟨U, op, hu, h⟩
theorem sub_closure (A : Region W) : Sub A (T.closure A) :=
  fun w ha _ _ hu => ⟨w,hu,ha⟩
theorem closure_sub {A C : Region W} (cl : T.Closed C) (h : Sub A C) :
    Sub (T.closure A) C := by
  intro w hw; apply Classical.byContradiction; intro hn
  obtain ⟨v,hv,ha⟩ := hw _ cl hn
  exact hv (h v ha)
theorem inter_closure {H A : Region W} (op : T.IsOpen H) :
    Sub (inter H (T.closure A)) (T.closure (inter H A)) := by
  intro w hw U ou uw
  obtain ⟨v,⟨uv,hv⟩,av⟩ := hw.2 (inter U H) (T.inter_open ou op) ⟨uw,hw.1⟩
  exact ⟨v,uv,hv,av⟩

/-- The opens are the sets that contain a basic neighborhood of each of their points. -/
def ofBasis (basic : I → Region W) (cover : ∀ w, ∃ i, basic i w)
    (refine : ∀ i j w, basic i w → basic j w →
      ∃ k, basic k w ∧ Sub (basic k) (inter (basic i) (basic j))) : Topology W where
  IsOpen U := ∀ w, U w → ∃ i, basic i w ∧ Sub (basic i) U
  full_open := fun w _ => (cover w).elim (fun i h => ⟨i,h,fun _ _ => trivial⟩)
  inter_open := by
    rintro U V ou ov w ⟨uw,vw⟩
    obtain ⟨i,iw,iu⟩ := ou w uw
    obtain ⟨j,jw,jv⟩ := ov w vw
    obtain ⟨k,kw,sub⟩ := refine i j w iw jw
    exact ⟨k,kw,fun v h => ⟨iu v (sub v h).1,jv v (sub v h).2⟩⟩
  union_open := by
    rintro S op w ⟨U,mem,uw⟩
    obtain ⟨i,iw,sub⟩ := op U mem w uw
    exact ⟨i,iw,fun v h => ⟨U,mem,sub v h⟩⟩

def discrete (W : Type) : Topology W where
  IsOpen := fun _ => True
  full_open := trivial
  inter_open := fun _ _ => trivial
  union_open := fun _ _ => trivial
@[simp] theorem discrete_interior (A : Region W) : (discrete W).interior A = A :=
  region_ext fun w => ⟨(discrete W).interior_sub _ w, (discrete W).sub_interior trivial (fun _ h => h) w⟩
@[simp] theorem discrete_closure (A : Region W) : (discrete W).closure A = A :=
  region_ext fun w => ⟨(discrete W).closure_sub trivial (fun _ h => h) w, (discrete W).sub_closure _ w⟩
end Topology

/-- Term interpretations are rigid. The indexed predicate symbols allow arbitrary finite
arities: a symbol is identified by its index together with the length of its argument list. -/
structure Interpretation (D W : Type) where
  arith : Arithmetic D
  pred : Nat → List D → Region W
  eqRel : D → D → Region W
  tr : D → Region W

abbrev Family (D W : Type) (n : Nat) := Env D n → Region W

def allRegion (T : Topology W) (P : D → Region W) : Region W :=
  T.interior (fun w => ∀ d, P d w)
def exRegion (T : Topology W) (P : D → Region W) : Region W :=
  T.closure (fun w => ∃ d, P d w)

def eval (F : Frame W) (T : Topology W) (I : Interpretation D W) :
    Formula n → Family D W n
  | .atom p ts, ρ => I.pred p (ts.map (Term.eval I.arith ρ))
  | .equal t u, ρ => I.eqRel (t.eval I.arith ρ) (u.eval I.arith ρ)
  | .truth t, ρ => I.tr (t.eval I.arith ρ)
  | .bot, _ => empty
  | .top, _ => full
  | .conj a b, ρ => inter (eval F T I a ρ) (eval F T I b ρ)
  | .disj a b, ρ => union (eval F T I a ρ) (eval F T I b ρ)
  | .impl a b, ρ => F.arrow (eval F T I a ρ) (eval F T I b ρ)
  | .all a, ρ => allRegion T (fun d => eval F T I a (extend d ρ))
  | .ex a, ρ => exRegion T (fun d => eval F T I a (extend d ρ))

theorem eval_subst (F : Frame W) (T : Topology W) (I : Interpretation D W)
    (A : Formula n) (σ : Fin n → Term m) (ρ : Env D m) :
    eval F T I (A.subst σ) ρ = eval F T I A (fun i => (σ i).eval I.arith ρ) := by
  induction A generalizing m <;>
    simp_all [Formula.subst, eval, List.map_map, Function.comp_def, Term.eval_lift]

theorem eval_weaken (F : Frame W) (T : Topology W) (I : Interpretation D W)
    (A : Formula n) (d : D) (ρ : Env D n) :
    eval F T I A.weaken (extend d ρ) = eval F T I A ρ := by
  rw [Formula.weaken, eval_subst]; rfl

theorem eval_inst (F : Frame W) (T : Topology W) (I : Interpretation D W)
    (A : Formula (n+1)) (t : Term n) (ρ : Env D n) :
    eval F T I (A.inst t) ρ = eval F T I A (extend (t.eval I.arith ρ) ρ) := by
  rw [Formula.inst, eval_subst]
  apply congrArg (eval F T I A)
  funext i; exact Fin.cases rfl (fun _ => rfl) i

structure Model (D W : Type) extends Interpretation D W where
  frame : Frame W
  topology : Topology W
  inhabit : Nonempty D
  Adm : {n : Nat} → Family D W n → Prop
  regular : ∀ {n} {P : Family D W n}, Adm P → ∀ ρ,
    frame.Up (P ρ) ∧ topology.IsOpen (P ρ) ∧ topology.Closed (P ρ)
  atoms : ∀ {n} (p : Nat) (ts : List (Term n)),
    Adm (fun ρ => pred p (ts.map (Term.eval arith ρ)))
  equality : ∀ {n} (t u : Term n), Adm (fun ρ => eqRel (t.eval arith ρ) (u.eval arith ρ))
  truth : ∀ {n} (t : Term n), Adm (fun ρ => tr (t.eval arith ρ))
  top : ∀ n, Adm (n := n) (fun _ => full)
  bot : ∀ n, Adm (n := n) (fun _ => empty)
  meet : ∀ {n} {P Q : Family D W n}, Adm P → Adm Q → Adm (fun ρ => inter (P ρ) (Q ρ))
  join : ∀ {n} {P Q : Family D W n}, Adm P → Adm Q → Adm (fun ρ => union (P ρ) (Q ρ))
  imp : ∀ {n} {P Q : Family D W n}, Adm P → Adm Q → Adm (fun ρ => frame.arrow (P ρ) (Q ρ))
  universal : ∀ {n} {P : Family D W (n+1)}, Adm P →
    Adm (fun ρ => allRegion topology (fun d => P (extend d ρ)))
  existential : ∀ {n} {P : Family D W (n+1)}, Adm P →
    Adm (fun ρ => exRegion topology (fun d => P (extend d ρ)))
  reindex : ∀ {n m} {P : Family D W n}, Adm P → ∀ σ : Fin n → Term m,
    Adm (fun ρ => P (fun i => (σ i).eval arith ρ))

namespace Model
variable (M : Model D W)
abbrev value (A : Formula n) := eval M.frame M.topology M.toInterpretation A

/-- Definability supplies the admissible families once every formula denotes a clopen upset. -/
def ofRegularFormulas (F : Frame W) (T : Topology W) (I : Interpretation D W) (nd : Nonempty D)
    (regular : ∀ {n} (A : Formula n) ρ, F.Up (eval F T I A ρ) ∧
      T.IsOpen (eval F T I A ρ) ∧ T.Closed (eval F T I A ρ)) : Model D W where
  toInterpretation := I
  frame := F
  topology := T
  inhabit := nd
  Adm := fun {n} P => ∃ A : Formula n, P = eval F T I A
  regular := fun ⟨A,h⟩ => h ▸ regular A
  atoms := fun p ts => ⟨.atom p ts,rfl⟩
  equality := fun t u => ⟨.equal t u,rfl⟩
  truth := fun t => ⟨.truth t,rfl⟩
  top := fun _ => ⟨.top,rfl⟩
  bot := fun _ => ⟨.bot,rfl⟩
  meet := fun ⟨a,h⟩ ⟨b,k⟩ => ⟨.conj a b,by subst_vars; rfl⟩
  join := fun ⟨a,h⟩ ⟨b,k⟩ => ⟨.disj a b,by subst_vars; rfl⟩
  imp := fun ⟨a,h⟩ ⟨b,k⟩ => ⟨.impl a b,by subst_vars; rfl⟩
  universal := fun ⟨a,h⟩ => ⟨.all a,by subst_vars; rfl⟩
  existential := fun ⟨a,h⟩ => ⟨.ex a,by subst_vars; rfl⟩
  reindex := fun ⟨a,h⟩ σ => ⟨a.subst σ,by subst_vars; funext ρ; exact (eval_subst ..).symm⟩

theorem admissible (A : Formula n) : M.Adm (M.value A) := by
  induction A with
  | atom => exact M.atoms _ _
  | equal => exact M.equality _ _
  | truth => exact M.truth _
  | bot => exact M.bot _
  | top => exact M.top _
  | conj _ _ a b => exact M.meet a b
  | disj _ _ a b => exact M.join a b
  | impl _ _ a b => exact M.imp a b
  | all _ h => exact M.universal h
  | ex _ h => exact M.existential h

theorem up (A : Formula n) (ρ : Env D n) : M.frame.Up (M.value A ρ) :=
  (M.regular (M.admissible A) ρ).1
theorem isOpen (A : Formula n) (ρ : Env D n) : M.topology.IsOpen (M.value A ρ) :=
  (M.regular (M.admissible A) ρ).2.1
theorem closed (A : Formula n) (ρ : Env D n) : M.topology.Closed (M.value A ρ) :=
  (M.regular (M.admissible A) ρ).2.2

theorem value_fusion (A B : Formula n) (ρ : Env D n) :
    M.value (A.fusion B) ρ = M.frame.prod (M.value A ρ) (M.value B ρ) :=
  M.frame.fusion (M.up B ρ)
end Model
end CK
