import TransparentTruthForCK.ResponseFamilies
import TransparentTruthForCK.Coding

namespace CK.ResponseDomain

/-- A rule reads a countable collection of tokens and returns one token. The
mask permits empty and finite collections as well as countably infinite ones. -/
inductive Token where
  | header (n : Nat)
  | column (n : Nat) (value : Token)
  | rule (mask : Nat → Prop) (tests : Nat → Token) (answer : Token)

/-- Two instructions can coexist if compatible tests have compatible answers. -/
def compatible : Token → Token → Prop
  | .header i, .header j => i = j
  | .column i a, .column j b => i = j → compatible a b
  | .rule p a t, .rule q b u =>
    (∀ i, p i → ∀ j, q j → compatible (a i) (b j)) → compatible t u
  | _, _ => True

private theorem compatible_refl (a : Token) : compatible a a := by
  induction a with
  | header => rfl
  | column _ _ ih => exact fun _ => ih
  | rule _ _ _ _ ih => exact fun _ => ih

private theorem compatible_comm (a b : Token) : compatible a b ↔ compatible b a := by
  induction a generalizing b with
  | header i => cases b <;> first | exact eq_comm | rfl
  | column i a ih =>
    cases b with
    | column j b => exact ⟨fun h eq => (ih b).mp (h eq.symm),fun h eq => (ih b).mpr (h eq.symm)⟩
    | header | rule => rfl
  | rule mask tests out ht ho =>
    cases b with
    | rule mask' tests' out' =>
      exact ⟨fun h obs => (ho _).mp (h (fun i hi j hj => (ht i _).mpr (obs j hj i hi))),
        fun h obs => (ho _).mpr (h (fun j hj i hi => (ht i _).mp (obs i hi j hj)))⟩
    | header | column => rfl

structure Move where
  has : Token → Prop
  coherent : ∀ a, has a → ∀ b, has b → compatible a b

def Included (a b : Move) := ∀ t, a.has t → b.has t
def Small (a : Move) := ∃ f : Nat → Token, ∀ t, a.has t → ∃ i, f i = t
def Monotone (f : Move → Move) := ∀ {a b}, Included a b → Included (f a) (f b)
def Responds (f : Move → Move) := Monotone f ∧
  ∀ a t, (f a).has t → ∃ v, Included v a ∧ Small v ∧ (f v).has t

theorem move_ext {a b : Move} (eq : ∀ t, a.has t ↔ b.has t) : a = b := by
  cases a; cases b; congr; funext t; exact propext (eq t)

def empty : Move := ⟨fun _ => False,fun _ h => h.elim⟩
def single (t : Token) : Move :=
  ⟨(· = t),by rintro _ rfl _ rfl; exact compatible_refl _⟩

theorem small_empty : Small empty := ⟨fun _ => .header 0,fun _ h => h.elim⟩
theorem small_single (t : Token) : Small (single t) :=
  ⟨fun _ => t,fun _ eq => ⟨0,eq.symm⟩⟩
theorem empty_included (a : Move) : Included empty a := fun _ h => h.elim
theorem included_refl (a : Move) : Included a a := fun _ h => h
theorem included_trans {a b c : Move} (h : Included a b) (k : Included b c) :
    Included a c := fun t ht => k t (h t ht)

def submove (a : Move) (p : Token → Prop) (h : ∀ t, p t → a.has t) : Move :=
  ⟨p,fun x hx y hy => a.coherent x (h x hx) y (h y hy)⟩

private noncomputable def unpair (n : Nat) : Nat × Nat := by
  classical
  exact if h : ∃ ij : Nat × Nat, Coding.pair ij.1 ij.2 = n then h.choose else (0,0)

private theorem unpair_pair (i j : Nat) : unpair (Coding.pair i j) = (i,j) := by
  classical
  have h : ∃ ij : Nat × Nat, Coding.pair ij.1 ij.2 = Coding.pair i j := ⟨(i,j),rfl⟩
  simp only [unpair,dif_pos h]
  exact Prod.ext (Coding.pair_eq.mp h.choose_spec).1 (Coding.pair_eq.mp h.choose_spec).2

/-- Countably many observations of one move can be made together. -/
theorem gather {a : Move} (v : Nat → Move) (sub : ∀ n, Included (v n) a)
    (small : ∀ n, Small (v n)) :
    ∃ b, Included b a ∧ Small b ∧ ∀ n, Included (v n) b := by
  let b := submove a (fun t => ∃ n, (v n).has t) (fun t ⟨n,h⟩ => sub n t h)
  refine ⟨b,fun t ⟨n,h⟩ => sub n t h,?_,fun n _ h => ⟨n,h⟩⟩
  let enum (i : Nat) : Nat → Token := (small i).choose
  refine ⟨fun k => enum (unpair k).1 (unpair k).2,?_⟩
  rintro t ⟨n,ht⟩
  obtain ⟨k,eq⟩ := (small n).choose_spec t ht
  exact ⟨Coding.pair n k,by dsimp only; rw [unpair_pair]; exact eq⟩

theorem gather_mask {a : Move} (p : Nat → Prop) (test : Nat → Move → Prop)
    (available : ∀ i, p i → ∃ b, Included b a ∧ Small b ∧ test i b)
    (mono : ∀ i b c, Included b c → test i b → test i c) :
    ∃ b, Included b a ∧ Small b ∧ ∀ i, p i → test i b := by
  classical
  let v (i : Nat) := if h : p i then (available i h).choose else empty
  have sub i : Included (v i) a := by
    dsimp only [v]; split
    · next h => exact (available i h).choose_spec.1
    · exact empty_included _
  have sm i : Small (v i) := by
    dsimp only [v]; split
    · next h => exact (available i h).choose_spec.2.1
    · exact small_empty
  obtain ⟨b,hb,sb,inc⟩ := gather v sub sm
  refine ⟨b,hb,sb,fun i hi => mono i _ b (inc i) ?_⟩
  simpa only [v,dif_pos hi] using (available i hi).choose_spec.2.2

theorem responds_comp {f g : Move → Move} (hf : Responds f) (hg : Responds g) :
    Responds (fun u => g (f u)) := by
  refine ⟨fun h => hg.1 (hf.1 h),?_⟩
  intro a t ht
  obtain ⟨v,sub,⟨enum,covers⟩,out⟩ := hg.2 _ _ ht
  obtain ⟨b,ba,sb,all⟩ := gather_mask (a := a) (fun i => v.has (enum i))
    (fun i b => (f b).has (enum i))
    (fun i hi => hf.2 a _ (sub _ hi)) (fun i _ _ h => hf.1 h _)
  have incl : Included v (f b) := by
    intro tok mem
    obtain ⟨i,rfl⟩ := covers _ mem
    exact all i mem
  exact ⟨b,ba,sb,hg.1 incl t out⟩

theorem responds_const (v : Move) : Responds (fun _ => v) :=
  ⟨fun _ => included_refl _,fun a _ h => ⟨empty,empty_included a,small_empty,h⟩⟩

theorem responds_id : Responds id :=
  ⟨fun h => h,fun _ t h => ⟨single t,fun _ eq => eq ▸ h,small_single _,rfl⟩⟩

private def tests (p : Nat → Prop) (rs : Nat → Token) : Token → Prop :=
  fun t => ∃ i, p i ∧ rs i = t
private def admissible (p : Nat → Prop) (rs : Nat → Token) :=
  ∀ i, p i → ∀ j, p j → compatible (rs i) (rs j)
private def support (p rs) (h : admissible p rs) : Move :=
  ⟨tests p rs,by rintro _ ⟨i,hi,rfl⟩ _ ⟨j,hj,rfl⟩; exact h i hi j hj⟩

/-- Application fires an instruction exactly when the input contains all its tests. -/
def app (e a : Move) : Move where
  has t := ∃ p rs, e.has (.rule p rs t) ∧ ∀ i, p i → a.has (rs i)
  coherent := by
    rintro t ⟨p,rs,h,match₁⟩ u ⟨q,ss,k,match₂⟩
    exact e.coherent _ h _ k (fun i hi j hj => a.coherent _ (match₁ i hi) _ (match₂ j hj))

theorem app_mono {e e' a a' : Move} (ee : Included e e') (aa : Included a a') :
    Included (app e a) (app e' a') := by
  rintro t ⟨p,rs,h,m⟩
  exact ⟨p,rs,ee _ h,fun i hi => aa _ (m i hi)⟩

/-- The trace of a map lists its countable sufficient observations. -/
def program (f : Move → Move) (hf : Monotone f) : Move where
  has
    | .rule p rs t => ∃ h : admissible p rs, (f (support p rs h)).has t
    | _ => False
  coherent := by
    intro x hx y hy
    cases x with
    | header | column => contradiction
    | rule p rs t =>
      cases y with
      | header | column => contradiction
      | rule q ss u =>
        obtain ⟨hp,ht⟩ := hx
        obtain ⟨hq,hu⟩ := hy
        intro cross
        let v := support p rs hp
        let w := support q ss hq
        have both (a b) (ha : v.has a) (hb : w.has b) : compatible a b := by
          obtain ⟨i,hi,rfl⟩ := ha
          obtain ⟨j,hj,rfl⟩ := hb
          exact cross i hi j hj
        let joint : Move := ⟨fun a => v.has a ∨ w.has a,by
          rintro a (ha|ha) b (hb|hb)
          · exact v.coherent _ ha _ hb
          · exact both _ _ ha hb
          · exact (compatible_comm _ _).mp (both _ _ hb ha)
          · exact w.coherent _ ha _ hb⟩
        exact (f joint).coherent _ (hf (a := v) (b := joint) (fun _ => Or.inl) _ ht) _
          (hf (a := w) (b := joint) (fun _ => Or.inr) _ hu)

theorem app_program {f : Move → Move} (h : Responds f) (a : Move) :
    app (program f h.1) a = f a := by
  apply move_ext; intro t
  constructor
  · rintro ⟨p,rs,⟨valid,out⟩,matched⟩
    have inc : Included (support p rs valid) a := fun _ ⟨i,hi,eq⟩ => eq ▸ matched i hi
    exact h.1 inc _ out
  · intro ht
    obtain ⟨v,sub,⟨rs,surj⟩,hv⟩ := h.2 a t ht
    let p := fun i => v.has (rs i)
    have valid : admissible p rs := fun i hi j hj => v.coherent _ hi _ hj
    have eq : support p rs valid = v := by
      apply move_ext; intro s
      constructor
      · rintro ⟨i,hi,rfl⟩; exact hi
      · intro hs; obtain ⟨i,rfl⟩ := surj _ hs; exact ⟨i,hs,rfl⟩
    exact ⟨p,rs,⟨valid,eq ▸ hv⟩,fun i hi => sub _ hi⟩

end CK.ResponseDomain
