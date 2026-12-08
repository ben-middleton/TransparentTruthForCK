import Std

namespace CK.Bounds

/-- All joins and meets, including the empty ones. The index may be any small type. -/
class Complete (A : Type) where
  le : A → A → Prop
  refl : ∀ a, le a a
  trans : ∀ {a b c}, le a b → le b c → le a c
  antisymm : ∀ {a b}, le a b → le b a → a = b
  sup : {I : Type} → (I → A) → A
  inf : {I : Type} → (I → A) → A
  lub : ∀ {I : Type} (f : I → A) x, le (sup f) x ↔ ∀ i, le (f i) x
  glb : ∀ {I : Type} (f : I → A) x, le x (inf f) ↔ ∀ i, le x (f i)

export Complete (le sup inf)
def two (a b : A) : Bool → A | false => a | true => b
def join [Complete A] (a b : A) := sup (two a b)
def meet [Complete A] (a b : A) := inf (two a b)
def bot [Complete A] : A := sup (fun x : Empty => x.elim)
def top [Complete A] : A := inf (fun x : Empty => x.elim)

variable [Complete A]
theorem below_sup (f : I → A) (i : I) : le (f i) (sup f) := (Complete.lub _ _).mp (Complete.refl _) i
theorem inf_below (f : I → A) (i : I) : le (inf f) (f i) := (Complete.glb _ _).mp (Complete.refl _) i
theorem least (a : A) : le bot a := (Complete.lub _ _).mpr (fun x => x.elim)
theorem greatest (a : A) : le a top := (Complete.glb _ _).mpr (fun x => x.elim)
theorem le_join (a b c : A) : le (join a b) c ↔ le a c ∧ le b c :=
  (Complete.lub _ _).trans ⟨fun h => ⟨h false,h true⟩,fun h i => by cases i <;> first | exact h.1 | exact h.2⟩
theorem le_meet (a b c : A) : le a (meet b c) ↔ le a b ∧ le a c :=
  (Complete.glb _ _).trans ⟨fun h => ⟨h false,h true⟩,fun h i => by cases i <;> first | exact h.1 | exact h.2⟩
theorem join_left (a b : A) : le a (join a b) := below_sup (two a b) false
theorem join_right (a b : A) : le b (join a b) := below_sup (two a b) true
theorem meet_left (a b : A) : le (meet a b) a := inf_below (two a b) false
theorem meet_right (a b : A) : le (meet a b) b := inf_below (two a b) true
theorem sup_mono {f g : I → A} (h : ∀ i, le (f i) (g i)) : le (sup f) (sup g) :=
  (Complete.lub _ _).mpr fun i => Complete.trans (h i) (below_sup g i)
theorem inf_mono {f g : I → A} (h : ∀ i, le (f i) (g i)) : le (inf f) (inf g) :=
  (Complete.glb _ _).mpr fun i => Complete.trans (inf_below f i) (h i)
theorem join_comm (a b : A) : join a b = join b a :=
  Complete.antisymm ((le_join ..).mpr ⟨join_right ..,join_left ..⟩) ((le_join ..).mpr ⟨join_right ..,join_left ..⟩)
theorem meet_comm (a b : A) : meet a b = meet b a :=
  Complete.antisymm ((le_meet ..).mpr ⟨meet_right ..,meet_left ..⟩) ((le_meet ..).mpr ⟨meet_right ..,meet_left ..⟩)
@[simp] theorem join_bot (a : A) : join a bot = a :=
  Complete.antisymm ((le_join ..).mpr ⟨Complete.refl _,least _⟩) (join_left ..)
@[simp] theorem bot_join (a : A) : join bot a = a := (join_comm ..).trans (join_bot _)
@[simp] theorem meet_bot (a : A) : meet a bot = bot := Complete.antisymm (meet_right ..) (least _)
@[simp] theorem bot_meet (a : A) : meet bot a = bot := (meet_comm ..).trans (meet_bot _)
@[simp] theorem meet_top (a : A) : meet a top = a := Complete.antisymm (meet_left ..) ((le_meet ..).mpr ⟨Complete.refl _,greatest _⟩)
@[simp] theorem top_meet (a : A) : meet top a = a := (meet_comm ..).trans (meet_top _)
theorem sup_const (a : A) (i : I) : sup (fun _ : I => a) = a :=
  Complete.antisymm ((Complete.lub _ _).mpr (fun _ => Complete.refl _)) (below_sup (fun _ : I => a) i)
theorem inf_const (a : A) (i : I) : inf (fun _ : I => a) = a :=
  Complete.antisymm (inf_below _ i) ((Complete.glb _ _).mpr (fun _ => Complete.refl _))

class Distributed (A : Type) [Complete A] : Prop where
  meet_sup : ∀ {I : Type} (a : A) (f : I → A), meet a (sup f) = sup (fun i => meet a (f i))
  join_inf : ∀ {I : Type} (a : A) (f : I → A), join a (inf f) = inf (fun i => join a (f i))

instance : Complete Prop where
  le p q := p → q
  refl _ := id
  trans h k := k ∘ h
  antisymm h k := propext ⟨h,k⟩
  sup f := ∃ i, f i
  inf f := ∀ i, f i
  lub _ _ := ⟨fun h i p => h ⟨i,p⟩,fun h ⟨i,p⟩ => h i p⟩
  glb _ _ := ⟨fun h i p => h p i,fun h p i => h i p⟩

@[simp] theorem prop_meet (p q : Prop) : meet p q = (p ∧ q) :=
  propext ⟨fun h => ⟨h false,h true⟩,fun h i => by cases i <;> first | exact h.1 | exact h.2⟩
@[simp] theorem prop_join (p q : Prop) : join p q = (p ∨ q) :=
  propext ⟨fun ⟨i,h⟩ => by cases i <;> first | exact Or.inl h | exact Or.inr h,fun h => h.elim (fun h => ⟨false,h⟩) (fun h => ⟨true,h⟩)⟩

instance : Distributed Prop where
  meet_sup := by intro I a f; simp only [prop_meet]; exact propext ⟨fun ⟨a,i,h⟩ => ⟨i,a,h⟩,fun ⟨i,a,h⟩ => ⟨a,i,h⟩⟩
  join_inf := by
    intro I a f; simp only [prop_join]
    exact propext ⟨fun h i => h.imp_right (fun t => t i),fun h => by by_cases yes : a; exact Or.inl yes; exact Or.inr (fun i => (h i).resolve_left yes)⟩

instance {I : Type} {T : I → Type} [∀ i, Complete (T i)] : Complete ((i : I) → T i) where
  le f g := ∀ i, le (f i) (g i)
  refl _ _ := Complete.refl _
  trans h k i := Complete.trans (h i) (k i)
  antisymm h k := funext fun i => Complete.antisymm (h i) (k i)
  sup f i := sup (fun j => f j i)
  inf f i := inf (fun j => f j i)
  lub _ _ := ⟨fun h j i => (Complete.lub ..).mp (h i) j,fun h i => (Complete.lub ..).mpr fun j => h j i⟩
  glb _ _ := ⟨fun h j i => (Complete.glb ..).mp (h i) j,fun h i => (Complete.glb ..).mpr fun j => h j i⟩

theorem meet_app {I : Type} {T : I → Type} [∀ i, Complete (T i)] (f g : (i : I) → T i) (i : I) :
    meet f g i = meet (f i) (g i) := congrArg inf (funext fun b => by cases b <;> rfl)
theorem join_app {I : Type} {T : I → Type} [∀ i, Complete (T i)] (f g : (i : I) → T i) (i : I) :
    join f g i = join (f i) (g i) := congrArg sup (funext fun b => by cases b <;> rfl)

instance {I : Type} {T : I → Type} [∀ i, Complete (T i)] [∀ i, Distributed (T i)] : Distributed ((i : I) → T i) where
  meet_sup a f := funext fun i => by
    rw [meet_app]; exact (Distributed.meet_sup _ _).trans (congrArg sup (funext fun j => (meet_app a (f j) i).symm))
  join_inf a f := funext fun i => by
    rw [join_app]; exact (Distributed.join_inf _ _).trans (congrArg inf (funext fun j => (join_app a (f j) i).symm))

end CK.Bounds
