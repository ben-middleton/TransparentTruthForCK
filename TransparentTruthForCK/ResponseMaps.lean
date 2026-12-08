import TransparentTruthForCK.ResponseDomain

namespace CK.ResponseDomain

def project (i : Nat) (a : Move) : Move :=
  ⟨fun t => a.has (.column i t),fun _ h _ k => a.coherent _ h _ k rfl⟩

def tuple (f : Nat → Move) : Move where
  has
    | .column i t => (f i).has t
    | _ => False
  coherent := by
    intro x hx y hy
    cases x with
    | column i a =>
      cases y with
      | column j b => rintro rfl; exact (f i).coherent _ hx _ hy
      | header | rule => contradiction
    | header | rule => contradiction

@[simp] theorem project_tuple (f : Nat → Move) (i : Nat) : project i (tuple f) = f i :=
  move_ext fun _ => Iff.rfl

def pair (a b : Move) := tuple (fun i => if i = 0 then a else b)

@[simp] theorem first_pair (a b : Move) : project 0 (pair a b) = a := by simp [pair]
@[simp] theorem second_pair (a b : Move) : project 1 (pair a b) = b := by simp [pair]

theorem responds_project (i : Nat) : Responds (project i) :=
  ⟨fun h _ ht => h _ ht, fun _ t ht =>
    ⟨single (.column i t),fun _ eq => eq ▸ ht,small_single _,rfl⟩⟩

theorem responds_tuple {fs : Nat → Move → Move} (h : ∀ i, Responds (fs i)) :
    Responds (fun a => tuple (fun i => fs i a)) := by
  constructor
  · intro a b inc t ht
    cases t with
    | header | rule => contradiction
    | column i t => exact (h i).1 inc t ht
  · intro a t ht
    cases t with
    | header | rule => contradiction
    | column i t => exact (h i).2 a t ht

theorem responds_pair {f g : Move → Move} (hf : Responds f) (hg : Responds g) :
    Responds (fun a => pair (f a) (g a)) := by
  apply responds_tuple; intro i
  by_cases h : i = 0 <;> simp only [h,if_true,if_false]
  · exact hf
  · exact hg

theorem two_observations {a b c : Move} (ba : Included b a) (ca : Included c a)
    (sb : Small b) (sc : Small c) :
    ∃ d, Included d a ∧ Small d ∧ Included b d ∧ Included c d := by
  let v (i : Nat) := if i = 0 then b else c
  have sub (i) : Included (v i) a := by dsimp only [v]; split <;> assumption
  have sm (i) : Small (v i) := by dsimp only [v]; split <;> assumption
  obtain ⟨d,da,sd,inc⟩ := gather v sub sm
  exact ⟨d,da,sd,inc 0,inc 1⟩

/-- Application itself is representable on paired inputs. -/
theorem responds_app {f g : Move → Move} (hf : Responds f) (hg : Responds g) :
    Responds (fun a => app (f a) (g a)) := by
  refine ⟨fun incl => app_mono (hf.1 incl) (hg.1 incl),?_⟩
  rintro a t ⟨p,rs,rule,read⟩
  obtain ⟨b,ba,sb,hb⟩ := hf.2 _ _ rule
  obtain ⟨c,ca,sc,hc⟩ := gather_mask p (fun i c => (g c).has (rs i))
    (fun i hi => hg.2 a _ (read i hi)) (fun i _ _ inc => hg.1 inc _)
  obtain ⟨d,da,sd,bd,cd⟩ := two_observations ba ca sb sc
  exact ⟨d,da,sd,p,rs,hf.1 bd _ hb,fun i hi => hg.1 cd _ (hc i hi)⟩

private theorem small_project (i : Nat) {a : Move} (sm : Small a) : Small (project i a) := by
  obtain ⟨f,h⟩ := sm
  let payload : Token → Token
    | .column _ t => t
    | _ => .header 0
  refine ⟨fun k => payload (f k),?_⟩
  intro t ht
  obtain ⟨j,eq⟩ := h _ ht
  exact ⟨j,congrArg payload eq⟩

private theorem section_responds {f : Move → Move} (hf : Responds f) (u : Move) :
    Responds (fun v => f (pair u v)) :=
  responds_comp (responds_pair (responds_const u) responds_id) hf

def curry (f : Move → Move) (hf : Responds f) (u : Move) :=
  program (fun v => f (pair u v)) (section_responds hf u).1

@[simp] theorem curry_apply {f : Move → Move} (hf : Responds f) (u v : Move) :
    app (curry f hf u) v = f (pair u v) := app_program (section_responds hf u) v

theorem responds_curry {f : Move → Move} (hf : Responds f) : Responds (curry f hf) := by
  constructor
  · intro a b incl t ht
    cases t with
    | header | column => contradiction
    | rule mask rs t =>
      obtain ⟨valid,out⟩ := ht
      exact ⟨valid,hf.1 ((responds_pair responds_id (responds_const _)).1 incl) _ out⟩
  · intro a t ht
    cases t with
    | header | column => contradiction
    | rule mask rs t =>
      obtain ⟨valid,out⟩ := ht
      obtain ⟨w,wle,sw,result⟩ := hf.2 _ _ out
      have sub : Included (project 0 w) a := by
        intro tok mem; exact wle (.column 0 tok) mem
      refine ⟨project 0 w,sub,small_project 0 sw,valid,hf.1 ?_ _ result⟩
      intro tok mem
      have big := wle tok mem
      cases tok with
      | header | rule => contradiction
      | column j tok =>
        by_cases h : j = 0
        · subst j; exact mem
        · simpa only [pair,tuple,h,if_false] using big

theorem unique_header (a : Move) {i j : Nat} (hi : a.has (.header i)) (hj : a.has (.header j)) :
    i = j := a.coherent _ hi _ hj

def tag (i : Nat) (v : Move) : Move where
  has
    | .header j => j = i
    | .column 0 t => v.has t
    | _ => False
  coherent := by
    intro a ha b hb
    cases a with
    | header k =>
      cases b with
      | header l => exact ha.trans hb.symm
      | column | rule => trivial
    | column k a =>
      cases k with
      | succ => contradiction
      | zero =>
        cases b with
        | column l b => rintro rfl; exact v.coherent _ ha _ hb
        | header | rule => trivial
    | rule => contradiction

@[simp] theorem project_tag (i : Nat) (v : Move) : project 0 (tag i v) = v :=
  move_ext (fun _ => Iff.rfl)

theorem responds_tag (i : Nat) : Responds (tag i) := by
  constructor
  · intro a b inc t ht
    cases t with
    | header => exact ht
    | rule => contradiction
    | column j t => cases j with
      | zero => exact inc _ ht
      | succ => contradiction
  · intro a t ht
    cases t with
    | header => exact ⟨empty,empty_included _,small_empty,ht⟩
    | rule => contradiction
    | column j t => cases j with
      | zero => exact ⟨single t,fun _ eq => eq ▸ ht,small_single _,rfl⟩
      | succ => contradiction

noncomputable def read (a : Move) : Option (Nat × Move) := by
  classical
  exact if h : ∃ i, a.has (.header i) then some (h.choose,project 0 a) else none

theorem read_of_header {a : Move} {i} (hi : a.has (.header i)) :
    read a = some (i,project 0 a) := by
  classical
  have ex : ∃ j, a.has (.header j) := ⟨i,hi⟩
  simp only [read,dif_pos ex,unique_header a ex.choose_spec hi]

theorem header_of_read {a : Move} {i v} (h : read a = some (i,v)) :
    a.has (.header i) ∧ v = project 0 a := by
  classical
  unfold read at h; split at h
  · next ex => cases h; exact ⟨ex.choose_spec,rfl⟩
  · contradiction

noncomputable def taggedInputs : TaggedInputs Move where
  initial := empty
  apply := app
  const v := ⟨program _ (responds_const v).1,app_program (responds_const v)⟩
  read := read
  tag := tag
  read_tag i u := by rw [read_of_header (i := i) (by rfl),project_tag]

/-- Countably many headers can be inspected before deciding which branch to run.
If any query is unanswered the result contains no tokens. -/
def branch (queries : Nat → Move → Move) (cases : (Nat → Nat) → Move → Move) (a : Move) : Move where
  has t := ∃ answers, (∀ i, (queries i a).has (.header (answers i))) ∧ (cases answers a).has t
  coherent := by
    rintro t ⟨x,hx,out⟩ u ⟨y,hy,out'⟩
    have eq : x = y := funext fun i => unique_header _ (hx i) (hy i)
    subst y; exact (cases x a).coherent _ out _ out'

theorem branch_selected {queries : Nat → Move → Move} {a : Move} (answers : Nat → Nat)
    (hit : ∀ i, (queries i a).has (.header (answers i))) (fs : (Nat → Nat) → Move → Move) :
    branch queries fs a = fs answers a := by
  apply move_ext; intro t
  constructor
  · rintro ⟨s,hs,h⟩
    have eq : s = answers := funext fun i => unique_header _ (hs i) (hit i)
    exact eq ▸ h
  · exact fun h => ⟨answers,hit,h⟩

theorem responds_branch {queries : Nat → Move → Move} {fs : (Nat → Nat) → Move → Move}
    (hq : ∀ i, Responds (queries i)) (hf : ∀ s, Responds (fs s)) :
    Responds (branch queries fs) := by
  constructor
  · rintro a b sub t ⟨s,hs,out⟩
    exact ⟨s,fun i => (hq i).1 sub _ (hs i),(hf s).1 sub _ out⟩
  · rintro a t ⟨s,hs,out⟩
    obtain ⟨b,ba,sb,hb⟩ := (hf s).2 a t out
    obtain ⟨c,ca,sc,hc⟩ := gather_mask (fun _ => True)
      (fun i v => (queries i v).has (.header (s i)))
      (fun i _ => (hq i).2 a _ (hs i)) (fun i _ _ sub => (hq i).1 sub _)
    obtain ⟨d,da,sd,bd,cd⟩ := two_observations ba ca sb sc
    exact ⟨d,da,sd,s,fun i => (hq i).1 cd _ (hc i trivial),(hf s).1 bd _ hb⟩

end CK.ResponseDomain
