import TransparentTruthForCK.Truth

namespace CK
namespace CountableWorlds

private noncomputable def pick {α : Type} (fallback : α) (P : α → Prop) : α := by
  classical
  exact if h : ∃ x, P x then h.choose else fallback

private theorem picked {P : α → Prop} (fallback : α) (h : ∃ x, P x) : P (pick fallback P) := by
  classical
  simp only [pick,dif_pos h,h.choose_spec]

inductive Name where
  | root
  | star : Name → Name
  | middle : Name → Name → Name → Name → Name
  | counter : Bool → Name → Sentence → Sentence → Name
  | near : Bool → Sentence → Sentence → Formula 1 → Name

private def encode : Name → Nat
  | .root => Coding.pair 0 0
  | .star a => Coding.pair 1 (encode a)
  | .middle a b c w => Coding.pair 2 (Coding.pair (encode a) (Coding.pair (encode b) (Coding.pair (encode c) (encode w))))
  | .counter side w a b => Coding.pair 3 (Coding.pair side.toNat (Coding.pair (encode w) (Coding.pair (Coding.code a) (Coding.code b))))
  | .near side p q a => Coding.pair 4 (Coding.pair side.toNat (Coding.pair (Coding.code p) (Coding.pair (Coding.code q) (Coding.code a))))

private theorem encode_eq (a b : Name) : encode a = encode b ↔ a = b := by
  have bit (u v : Bool) : u.toNat = v.toNat ↔ u = v := by cases u <;> cases v <;> decide
  induction a generalizing b <;> cases b <;> simp only [encode,Coding.pair_eq,Coding.code_eq,bit,reduceCtorEq] at * <;> simp_all

variable (M : Model Nat W)
private def basic (p q : Sentence) : Region W := fun w => M.value p emptyEnv w ∧ ¬ M.value q emptyEnv w

private def counterTest (w : W) (A B : Sentence) (uv : W × W) :=
  M.frame.edge w uv.1 uv.2 ∧ M.value A emptyEnv uv.1 ∧ ¬ M.value B emptyEnv uv.2

private def nearTest (pos : Bool) (p q : Sentence) (A : Formula 1) (w : W) :=
  basic M p q w ∧ ∃ d, if pos then M.value A (extend d emptyEnv) w else ¬ M.value A (extend d emptyEnv) w

private noncomputable def world (M : Model Nat W) : Name → W
  | .root => M.frame.g
  | .star a => M.frame.star (world M a)
  | .middle a b c w => pick M.frame.g (fun m =>
      M.frame.edge (world M a) (world M b) m ∧ M.frame.edge m (world M c) (world M w))
  | .counter side w a b =>
    let uv : W × W := pick (M.frame.g,M.frame.g) (counterTest M (world M w) a b)
    if side then uv.2 else uv.1
  | .near pos p q a => pick M.frame.g (nearTest M pos p q a)

def World := { w : W // ∃ name, world M name = w }

private noncomputable def named (a : Name) : World M := ⟨world M a,a,rfl⟩

theorem countable : ∃ code : World M → Nat, ∀ x y, code x = code y → x = y := by
  refine ⟨fun w => encode w.property.choose,?_⟩
  intro x y h
  have same := (encode_eq _ _).mp h
  exact Subtype.ext (x.property.choose_spec.symm.trans ((congrArg (world M) same).trans y.property.choose_spec))

private theorem intermediate (a b c w : World M)
    (h : ∃ m, M.frame.edge a.val b.val m ∧ M.frame.edge m c.val w.val) :
    ∃ m : World M, M.frame.edge a.val b.val m.val ∧ M.frame.edge m.val c.val w.val := by
  obtain ⟨_,na,rfl⟩ := a; obtain ⟨_,nb,rfl⟩ := b
  obtain ⟨_,nc,rfl⟩ := c; obtain ⟨_,nw,rfl⟩ := w
  exact ⟨named M (.middle na nb nc nw),picked _ h⟩

noncomputable def frame : Frame (World M) where
  le a b := M.frame.le a.val b.val
  edge a b c := M.frame.edge a.val b.val c.val
  g := named M .root
  star a := ⟨M.frame.star a.val,by
    obtain ⟨w,n,rfl⟩ := a
    exact ⟨.star n,rfl⟩⟩
  refl a := M.frame.refl a.val
  trans := M.frame.trans
  antisymm h k := Subtype.ext (M.frame.antisymm h k)
  least a := M.frame.least a.val
  invol a := Subtype.ext (M.frame.invol a.val)
  reverse := M.frame.reverse
  unit := M.frame.unit
  swap := M.frame.swap
  rotate := M.frame.rotate
  mono := M.frame.mono
  assoc := by
    intro a b c w
    constructor
    · rintro ⟨m,ab,mc⟩
      obtain ⟨v,bc,av⟩ := M.frame.assoc.mp ⟨m.val,ab,mc⟩
      obtain ⟨u,bc,ua⟩ := intermediate M b c a w ⟨v,bc,M.frame.swap av⟩
      exact ⟨u,bc,M.frame.swap ua⟩
    · rintro ⟨m,bc,am⟩
      exact intermediate M a b c w (M.frame.assoc.mpr ⟨m.val,bc,am⟩)

private def pull (U : Region W) : Region (World M) := fun w => U w.val

private theorem old_open (p q : Sentence) : M.topology.IsOpen (basic M p q) :=
  M.topology.inter_open (M.isOpen p _) (M.closed q _)

def topology : Topology (World M) := Topology.ofBasis
  (fun i : Sentence × Sentence => pull M (basic M i.1 i.2))
  (fun _ => ⟨(.top,.bot),trivial,id⟩)
  (by
    rintro ⟨p,q⟩ ⟨a,b⟩ w ⟨hp,hq⟩ ⟨ha,hb⟩
    exact ⟨(p.conj a,q.disj b),⟨⟨hp,ha⟩,fun h => h.elim hq hb⟩,
      fun _ ⟨⟨x,y⟩,no⟩ => ⟨⟨x,fun u => no (Or.inl u)⟩,y,fun v => no (Or.inr v)⟩⟩)

private theorem closed_instance (S : StandardArithmetic M) (A : Formula (n+1)) (ρ : Env Nat n) :
    ∃ B : Formula 1, ∀ d, M.value B (extend d emptyEnv) = M.value A (extend d ρ) := by
  refine ⟨A.subst (Term.liftSubst (fun i => Term.numeral (ρ i))),?_⟩
  intro d
  simp only [Model.value,eval_subst,Term.eval_lift,S.operations,Term.eval_numeral]

private theorem open_pull (S : StandardArithmetic M) (A : Formula n) (ρ : Env Nat n) :
    (topology M).IsOpen (pull M (M.value A ρ)) := by
  intro w h
  refine ⟨(A.close ρ,.bot),⟨?_,id⟩,?_⟩
  · rw [S.value_close]; exact h
  · intro v hv; have z := hv.1; rwa [S.value_close] at z

private theorem closed_pull (S : StandardArithmetic M) (A : Formula n) (ρ : Env Nat n) :
    (topology M).Closed (pull M (M.value A ρ)) := by
  intro w h
  refine ⟨(.top,A.close ρ),⟨trivial,?_⟩,?_⟩
  · rw [S.value_close]; exact h
  · intro v hv; have z := hv.2; rwa [S.value_close] at z

private theorem counterexample (S : StandardArithmetic M) (A B : Formula n) (ρ : Env Nat n)
    (w : World M) (h : ¬ M.value (A.impl B) ρ w.val) :
    ∃ u v : World M, M.frame.edge w.val u.val v.val ∧ M.value A ρ u.val ∧ ¬ M.value B ρ v.val := by
  classical
  obtain ⟨v,nw,rfl⟩ := w
  have existsPair : ∃ uv, counterTest M (world M nw) (A.close ρ) (B.close ρ) uv := by
    apply Classical.byContradiction; intro no
    apply h; intro a b e av; apply Classical.byContradiction; intro bv
    apply no; refine ⟨(a,b),e,?_,?_⟩ <;> rwa [S.value_close]
  have choice := picked (M.frame.g,M.frame.g) existsPair
  refine ⟨named M (.counter false nw (A.close ρ) (B.close ρ)),
    named M (.counter true nw (A.close ρ) (B.close ρ)),choice.1,?_,?_⟩
  · have av := choice.2.1; rwa [S.value_close] at av
  · have bv := choice.2.2; rwa [S.value_close] at bv

private theorem near_instance (S : StandardArithmetic M) (pos : Bool) (p q : Sentence)
    (A : Formula (n+1)) (ρ : Env Nat n)
    (h : ∃ w, basic M p q w ∧ ∃ d, if pos then M.value A (extend d ρ) w else ¬ M.value A (extend d ρ) w) :
    ∃ w : World M, basic M p q w.val ∧ ∃ d, if pos then M.value A (extend d ρ) w.val else ¬ M.value A (extend d ρ) w.val := by
  obtain ⟨a,agrees⟩ := closed_instance M S A ρ
  have ex : ∃ w, nearTest M pos p q a w := by simpa only [nearTest,agrees] using h
  refine ⟨named M (.near pos p q a),?_⟩
  simpa only [nearTest,agrees] using picked M.frame.g ex

private theorem pull_all (S : StandardArithmetic M) (A : Formula (n+1)) (ρ : Env Nat n) :
    allRegion (topology M) (fun d => pull M (M.value A (extend d ρ))) = pull M (M.value (.all A) ρ) := by
  apply region_ext; intro w
  constructor
  · rintro ⟨U,op,uw,sub⟩
    obtain ⟨⟨p,q⟩,bw,bu⟩ := op w uw
    refine ⟨basic M p q,old_open M p q,bw,?_⟩
    intro v bv d; apply Classical.byContradiction; intro bad
    obtain ⟨t,bt,k,hk⟩ := near_instance M S false p q A ρ ⟨v,bv,d,bad⟩
    exact hk (sub t (bu t bt) k)
  · apply (topology M).sub_interior (open_pull M S (.all A) ρ)
    intro v h; exact M.topology.interior_sub _ v.val h

private theorem pull_ex (S : StandardArithmetic M) (A : Formula (n+1)) (ρ : Env Nat n) :
    exRegion (topology M) (fun d => pull M (M.value A (extend d ρ))) = pull M (M.value (.ex A) ρ) := by
  apply region_ext; intro w
  constructor
  · apply (topology M).closure_sub (closed_pull M S (.ex A) ρ)
    intro v h; exact M.topology.sub_closure _ v.val h
  · intro h U op uw
    obtain ⟨⟨p,q⟩,bw,bu⟩ := op w uw
    have ex := h (basic M p q) (old_open M p q) bw
    obtain ⟨t,bt,k,hk⟩ := near_instance M S true p q A ρ ex
    exact ⟨t,bu t bt,k,hk⟩

private def interpretation : Interpretation Nat (World M) where
  arith := M.arith
  eqRel x y := pull M (M.eqRel x y)
  pred p ts := pull M (M.pred p ts)
  tr x := pull M (M.tr x)

theorem value (S : StandardArithmetic M) (A : Formula n) (ρ : Env Nat n) :
    eval (frame M) (topology M) (interpretation M) A ρ = pull M (M.value A ρ) := by
  induction A with
  | equal | atom | top | bot | truth => rfl
  | conj a b ha hb | disj a b ha hb => simp only [eval,ha,hb]; rfl
  | all a ha => simp only [eval,ha]; exact pull_all M S a ρ
  | ex a ha => simp only [eval,ha]; exact pull_ex M S a ρ
  | impl a b ha hb =>
    simp only [eval,ha,hb]
    apply region_ext; intro w
    constructor
    · intro hw; apply Classical.byContradiction; intro fail
      obtain ⟨u,v,e,au,nb⟩ := counterexample M S a b ρ w fail
      exact nb (hw u v e au)
    · intro hw u v e av; exact hw u.val v.val e av

noncomputable def model (S : StandardArithmetic M) : Model Nat (World M) :=
  Model.ofRegularFormulas (frame M) (topology M) (interpretation M) ⟨0⟩ (by
    intro n A ρ; rw [value M S]
    exact ⟨fun {u v} h av => M.up A ρ (u := u.val) (v := v.val) h av,open_pull M S A ρ,closed_pull M S A ρ⟩)

theorem preserves (S : StandardArithmetic M) (A : Formula n) (ρ : Env Nat n) (w : World M) :
    (model M S).value A ρ w ↔ M.value A ρ w.val :=
  Iff.of_eq (congrFun (value M S A ρ) w)

theorem standard (S : StandardArithmetic M) : StandardArithmetic (model M S) :=
  ⟨S.operations,fun x y w => S.identity x y w.val⟩

theorem transparent (S : StandardArithmetic M) (tr : Transparent M) : Transparent (model M S) := by
  intro A; apply region_ext; intro w
  exact ((preserves M S A emptyEnv w).trans (Iff.of_eq (congrFun (tr A).symm w.val))).symm

theorem witnesses (S : StandardArithmetic M) (h : RootWitnesses M) : RootWitnesses (model M S) := by
  intro A ex
  obtain ⟨k,hk⟩ := h A ((preserves M S _ emptyEnv (named M .root)).mp ex)
  exact ⟨k,(preserves M S _ emptyEnv (named M .root)).mpr hk⟩

end CountableWorlds
end CK
