import TransparentTruthForCK.ResponseMaps

namespace CK.Coefficients

/-- Addresses distinguish pair projections, tuple projections and the tag payload. -/
inductive Site (K : Type) where
  | header
  | left : Site K → Site K
  | right : Site K → Site K
  | payload : Site K → Site K
  | column : K → Site K → Site K

structure Move (K : Type) where
  cell : Site K → K → Prop
  unique : ∀ r i j, cell r i → cell r j → i = j

namespace Move
def Sub (u v : Move K) := ∀ r i, u.cell r i → v.cell r i
def Mono (f : Move K → Move K) := ∀ {a b}, Sub a b → Sub (f a) (f b)
def Mono₂ (f : Move K → Move K → Move K) := ∀ {a b c d}, Sub a b → Sub c d → Sub (f a c) (f b d)

theorem sub_refl (a : Move K) : Sub a a := fun _ _ h => h
theorem sub_trans {a b c : Move K} (h : Sub a b) (g : Sub b c) : Sub a c := fun r i m => g r i (h r i m)
theorem ext {a b : Move K} (ab : Sub a b) (ba : Sub b a) : a = b := by
  cases a; cases b; congr; funext r i; exact propext ⟨ab r i,ba r i⟩

def empty : Move K := ⟨fun _ _ => False,fun _ _ _ h => h.elim⟩
def project (site : Site K → Site K) (u : Move K) : Move K :=
  ⟨fun r i => u.cell (site r) i,fun r => u.unique (site r)⟩

def pair (u v : Move K) : Move K where
  cell
    | .left r => u.cell r
    | .right r => v.cell r
    | _ => fun _ => False
  unique := by intro r i j; cases r <;> first | exact u.unique _ _ _ | exact v.unique _ _ _ | exact fun h => h.elim

@[simp] theorem left_pair (u v : Move K) : project .left (pair u v) = u := ext (sub_refl _) (sub_refl _)
@[simp] theorem right_pair (u v : Move K) : project .right (pair u v) = v := ext (sub_refl _) (sub_refl _)

theorem project_mono (site : Site K → Site K) : Mono (project site) := fun sub r i => sub (site r) i
theorem pair_mono : Mono₂ (pair (K := K)) := by
  intro a b c d ab cd r i h; cases r <;> first | apply ab _ _ h | apply cd _ _ h | contradiction

def tuple (f : K → Move K) : Move K where
  cell
    | .column k r => (f k).cell r
    | _ => fun _ => False
  unique := by intro r i j; cases r <;> first | exact (f _).unique _ _ _ | exact fun h => h.elim

@[simp] theorem project_tuple (f : K → Move K) (k : K) :
    project (.column k) (tuple f) = f k := ext (sub_refl _) (sub_refl _)

theorem tuple_mono {f g : K → Move K} (h : ∀ k, Sub (f k) (g k)) : Sub (tuple f) (tuple g) := by
  intro r i hi; cases r <;> first | exact h _ _ _ hi | contradiction

def tag (k : K) (u : Move K) : Move K where
  cell
    | .header => (· = k)
    | .payload r => u.cell r
    | _ => fun _ => False
  unique := by intro r i j; cases r <;> first | exact fun a b => a.trans b.symm | exact u.unique _ _ _ | exact fun h => h.elim

@[simp] theorem payload_tag (k : K) (a : Move K) : project .payload (tag k a) = a :=
  ext (sub_refl _) (sub_refl _)
theorem tag_mono (k : K) : Mono (tag k) := by
  intro a b sub r i h; cases r <;> first | exact sub _ _ h | exact h

/-- Any cell supported by previously derived cells can be added to the feedback move. -/
private inductive Derives (f : Move K → Move K) : Site K → K → Prop where
  | step (u : Move K) (inputs : ∀ r i, u.cell r i → Derives f r i) {r i} :
      (f u).cell r i → Derives f r i

private theorem compatible_derivations {f : Move K → Move K} (mf : Mono f)
    {r i} (di : Derives f r i) : ∀ j, Derives f r j → i = j := by
  induction di with
  | step u hu out ih =>
    intro j dj
    cases dj with
    | step v hv out' =>
      let united : Move K := ⟨fun r i => u.cell r i ∨ v.cell r i,by
        rintro s k l (uk|vk) (ul|vl)
        · exact u.unique _ _ _ uk ul
        · exact ih s k uk l (hv s l vl)
        · exact (ih s l ul k (hv s k vk)).symm
        · exact v.unique _ _ _ vk vl⟩
      exact (f united).unique _ _ _ (mf (a := u) (b := united) (fun _ _ => Or.inl) _ _ out)
        (mf (a := v) (b := united) (fun _ _ => Or.inr) _ _ out')

def feedback (f : Move K → Move K) (mf : Mono f) : Move K :=
  ⟨Derives f,fun _ _ _ h => compatible_derivations mf h _⟩

theorem feedback_eq (f : Move K → Move K) (mf : Mono f) :
    feedback f mf = f (feedback f mf) := by
  apply ext
  · rintro r i (h : Derives f r i)
    cases h with
    | step u inc out => exact mf (b := feedback f mf) inc _ _ out
  · intro r i h; exact .step (feedback f mf) (sub_refl _) h

theorem feedback_mono {f g : Move K → Move K} (mf : Mono f) (mg : Mono g)
    (cmp : ∀ a, Sub (f a) (g a)) : Sub (feedback f mf) (feedback g mg) := by
  intro r i h
  change Derives f r i at h
  induction h with
  | step u _ out ih =>
    exact Derives.step (feedback g mg) (sub_refl _)
      (mg (a := u) (b := feedback g mg) ih _ _ (cmp u _ _ out))

end Move
end CK.Coefficients
