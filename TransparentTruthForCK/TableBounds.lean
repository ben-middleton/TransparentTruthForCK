import TransparentTruthForCK.TableOrder

namespace CK.Coefficients

structure Indices (I K : Type) where
  key : I → K
  injective : ∀ {i j}, key i = key j → i = j

namespace Indices
open Move
variable (E : Indices I K)

noncomputable def read (u : Move K) : Option I := by
  classical
  exact if h : ∃ i, u.cell .header (E.key i) then some h.choose else none

theorem read_hit {u : Move K} {i : I} (hi : u.cell .header (E.key i)) : E.read u = some i := by
  classical
  have ex : ∃ j, u.cell .header (E.key j) := ⟨i,hi⟩
  simp only [read,dif_pos ex, E.injective (u.unique _ _ _ ex.choose_spec hi)]

theorem hit_of_read {u : Move K} {i : I} (h : E.read u = some i) : u.cell .header (E.key i) := by
  classical
  unfold read at h; split at h
  · next ex => cases h; exact ex.choose_spec
  · contradiction

def columns (f : I → Move K) : Move K where
  cell
    | .column k r, v => ∃ i, E.key i = k ∧ (f i).cell r v
    | _, _ => False
  unique := by
    intro r i j; cases r <;> try exact fun h => h.elim
    rintro ⟨a,h,ha⟩ ⟨b,k,hb⟩
    obtain rfl := E.injective (h.trans k.symm)
    exact (f a).unique _ _ _ ha hb

@[simp] theorem project_columns (f : I → Move K) (i : I) :
    project (.column (E.key i)) (E.columns f) = f i := by
  apply Move.ext
  · rintro r v ⟨j,eq,hit⟩; obtain rfl := E.injective eq; exact hit
  · intro r v h; exact ⟨i,rfl,h⟩

theorem columns_mono {f g : I → Move K} (h : ∀ i, Move.Sub (f i) (g i)) : Move.Sub (E.columns f) (E.columns g) := by
  intro r v hv; cases r <;> try contradiction
  obtain ⟨i,eq,hv⟩ := hv; exact ⟨i,eq,h i _ _ hv⟩

noncomputable def select (u : Move K) (f : I → Move K) : Move K :=
  match E.read u with
  | some i => f i
  | none => Move.empty

theorem select_mono {u v : Move K} {f g : I → Move K}
    (sub : Move.Sub u v) (h : ∀ i, Move.Sub (f i) (g i)) : Move.Sub (E.select u f) (E.select v g) := by
  cases eq : E.read u with
  | none => simp only [select,eq]; exact fun _ _ h => h.elim
  | some i =>
    have hv := E.read_hit (sub _ _ (E.hit_of_read eq))
    simpa only [select,eq,hv] using h i

end Indices

namespace Table
open Move
variable (V : Scalars S) (E : Indices I K)

noncomputable def sup (T : I → Table K S) : Table K S := fun a x =>
  match E.read a with
  | some i => T i (project .payload a) (project (.column (E.key i)) x)
  | none => V.zero

noncomputable def inf (T : I → Table K S) : Table K S := fun a x =>
  match E.read x with
  | some i => T i (project (.column (E.key i)) a) (project .payload x)
  | none => V.one

theorem injection (T : I → Table K S) (i : I) : Below V (T i) (sup V E T) := by
  refine ⟨⟨_,fun a _ => tag (E.key i) a,projection (.column (E.key i)) second_mono,fun h _ => tag_mono _ h,?_⟩⟩
  intro a y
  simp only [sup,E.read_hit (u := tag (E.key i) a) (i := i) rfl,payload_tag]; exact V.refl _

theorem sup_lub (T : I → Table K S) (B : Table K S) : Below V (sup V E T) B ↔ ∀ i, Below V (T i) B := by
  constructor
  · exact fun h i => trans V (injection V E T i) h
  · intro h
    let p i := Classical.choice (h i)
    let counter (a y : Move K) := E.columns (fun i => (p i).challenge (project .payload a) y)
    let answer (a y : Move K) := E.select a (fun i => (p i).answer (project .payload a) y)
    refine ⟨⟨counter,answer,fun h k => E.columns_mono (fun i => (p i).challenge_mono (project_mono _ h) k),
      fun h k => E.select_mono h (fun i => (p i).answer_mono (project_mono _ h) k),?_⟩⟩
    intro a y
    cases eq : E.read a with
    | none => simp only [sup,eq]; apply V.least
    | some i => simpa only [sup,counter,answer,Indices.select,eq,E.project_columns] using (p i).valid (project .payload a) y

theorem projection_inf (T : I → Table K S) (i : I) : Below V (inf V E T) (T i) := by
  refine ⟨⟨fun _ y => tag (E.key i) y,_,fun _ h => tag_mono _ h,projection (.column (E.key i)) first_mono,?_⟩⟩
  intro a y
  simp only [inf,E.read_hit (u := tag (E.key i) y) (i := i) rfl,payload_tag]; exact V.refl _

theorem inf_glb (T : I → Table K S) (A : Table K S) : Below V A (inf V E T) ↔ ∀ i, Below V A (T i) := by
  constructor
  · exact fun h i => trans V h (projection_inf V E T i)
  · intro h
    let p i := Classical.choice (h i)
    let counter (a y : Move K) := E.select y (fun i => (p i).challenge a (project .payload y))
    let answer (a y : Move K) := E.columns (fun i => (p i).answer a (project .payload y))
    refine ⟨⟨counter,answer,fun h k => E.select_mono k (fun i => (p i).challenge_mono h (project_mono _ k)),
      fun h k => E.columns_mono (fun i => (p i).answer_mono h (project_mono _ k)),?_⟩⟩
    intro a y
    cases eq : E.read y with
    | none => simp only [inf,eq]; apply V.greatest
    | some i => simpa only [inf,counter,answer,Indices.select,eq,E.project_columns] using (p i).valid a (project .payload y)

end Table
end CK.Coefficients
