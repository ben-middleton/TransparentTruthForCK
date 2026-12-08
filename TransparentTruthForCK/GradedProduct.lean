import TransparentTruthForCK.CompleteBounds

namespace CK.Bounds

instance [Complete A] [Complete B] : Complete (A × B) where
  le a b := le a.1 b.1 ∧ le a.2 b.2
  refl _ := ⟨Complete.refl _,Complete.refl _⟩
  trans l r := ⟨Complete.trans l.1 r.1,Complete.trans l.2 r.2⟩
  antisymm l r := Prod.ext (Complete.antisymm l.1 r.1) (Complete.antisymm l.2 r.2)
  sup f := (sup (fun j => (f j).1),sup (fun j => (f j).2))
  inf f := (inf (fun j => (f j).1),inf (fun j => (f j).2))
  lub _ _ := ⟨fun ⟨a,b⟩ i => ⟨(Complete.lub ..).mp a i,(Complete.lub ..).mp b i⟩,
    fun h => ⟨(Complete.lub ..).mpr (fun i => (h i).1),(Complete.lub ..).mpr (fun i => (h i).2)⟩⟩
  glb _ _ := ⟨fun ⟨a,b⟩ i => ⟨(Complete.glb ..).mp a i,(Complete.glb ..).mp b i⟩,
    fun h => ⟨(Complete.glb ..).mpr (fun i => (h i).1),(Complete.glb ..).mpr (fun i => (h i).2)⟩⟩

private theorem prod_meet [Complete A] [Complete B] (x y : A × B) :
    meet x y = (meet x.1 y.1, meet x.2 y.2) :=
  Prod.ext (congrArg inf (funext fun b => by cases b <;> rfl)) (congrArg inf (funext fun b => by cases b <;> rfl))

private theorem prod_join [Complete A] [Complete B] (x y : A × B) :
    join x y = (join x.1 y.1, join x.2 y.2) :=
  Prod.ext (congrArg sup (funext fun b => by cases b <;> rfl)) (congrArg sup (funext fun b => by cases b <;> rfl))

instance [Complete A] [Complete B] [Distributed A] [Distributed B] : Distributed (A × B) where
  meet_sup a f := by
    simp only [prod_meet]
    exact Prod.ext (Distributed.meet_sup ..) (Distributed.meet_sup ..)
  join_inf a f := by
    simp only [prod_join]
    exact Prod.ext (Distributed.join_inf ..) (Distributed.join_inf ..)

theorem sup_bot {I : Type} [Complete A] : sup (fun _ : I => (bot : A)) = bot :=
  Complete.antisymm ((Complete.lub ..).mpr (fun _ => Complete.refl _)) (least _)

theorem sup_swap [Complete A] (f : I → J → A) :
    sup (fun i => sup (f i)) = sup (fun j => sup (fun i => f i j)) := by
  apply Complete.antisymm <;> apply (Complete.lub ..).mpr <;> intro i <;> apply (Complete.lub ..).mpr <;> intro j
  · exact Complete.trans (below_sup (fun i => f i j) i) (below_sup (fun j => sup (fun i => f i j)) j)
  · exact Complete.trans (below_sup (f j) i) (below_sup (fun j => sup (f j)) j)

def Preserves [Complete A] [Complete B] (g : A → B) :=
  ∀ {I : Type} (f : I → A), g (sup f) = sup (fun i => g (f i))

theorem Preserves.comp [Complete A] [Complete B] [Complete C] {f : A → B} {g : B → C}
    (hg : Preserves g) (hf : Preserves f) : Preserves (fun x => g (f x)) :=
  fun s => (congrArg g (hf s)).trans (hg _)

theorem preserve_bot [Complete A] [Complete B] {g : A → B} (h : Preserves g) : g bot = bot := by
  exact (h (fun i : Empty => i.elim)).trans (congrArg sup (funext fun i => i.elim))

section
variable {G : Type} [DecidableEq G] {T : G → Type} [∀ i, Complete (T i)]
def single (i : G) (a : T i) (j : G) : T j := if eq : i = j then eq ▸ a else bot
@[simp] theorem single_same (i : G) (a : T i) : single i a i = a := dif_pos rfl
theorem single_else {i j : G} (h : i ≠ j) (a : T i) : single i a j = bot := dif_neg h

theorem single_preserves (i : G) : Preserves (single (T := T) i) := by
  intro I f
  funext j
  change single i (sup f) j = sup (fun k => single i (f k) j)
  by_cases eq : i = j
  · subst j; simp only [single_same]
  · simp only [single_else eq,sup_bot]

theorem single_le {i : G} (a : T i) (x : (j : G) → T j) : le (single i a) x ↔ le a (x i) := by
  constructor
  · intro h; simpa only [single_same] using h i
  · intro h j; by_cases eq : i = j
    · subst j; simpa only [single_same]
    · rw [single_else eq]; apply least

theorem decompose (x : (j : G) → T j) : sup (fun i => single i (x i)) = x := by
  apply Complete.antisymm ((Complete.lub ..).mpr fun i => (single_le ..).mpr (Complete.refl _))
  intro i
  have h := below_sup (fun j => single j (x j)) i
  simpa only [single_same] using h i

theorem single_sup {B : Type} [Complete B] (i : G) (a : T i) (f : (j : G) → T j → B)
    (zero : ∀ j, f j bot = bot) : sup (fun j => f j (single i a j)) = f i a := by
  apply Complete.antisymm
  · apply (Complete.lub ..).mpr; intro j
    by_cases eq : i = j
    · subst j; rw [single_same]; apply Complete.refl
    · rw [single_else eq,zero]; apply least
  · simpa only [single_same] using below_sup (fun j => f j (single i a j)) i
end

end CK.Bounds
