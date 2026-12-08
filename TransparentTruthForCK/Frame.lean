import Std

namespace CK
abbrev Region (W : Type) := W → Prop
def Sub (A B : Region W) := ∀ w, A w → B w

structure Frame (W : Type) where
  le : W → W → Prop
  g : W
  star : W → W
  edge : W → W → W → Prop
  refl : ∀ w, le w w
  trans : ∀ {u v w}, le u v → le v w → le u w
  antisymm : ∀ {u v}, le u v → le v u → u = v
  least : ∀ w, le g w
  invol : ∀ w, star (star w) = w
  reverse : ∀ {u v}, le u v → le (star v) (star u)
  unit : ∀ {u v}, edge g u v ↔ le u v
  swap : ∀ {u v w}, edge u v w → edge v u w
  rotate : ∀ {u v w}, edge u v w → edge u (star w) (star v)
  mono : ∀ {a b c u v w}, le a u → le b v → le w c → edge u v w → edge a b c
  assoc : ∀ {a b c w}, (∃ m, edge a b m ∧ edge m c w) ↔
    (∃ m, edge b c m ∧ edge a m w)

theorem region_ext {A B : Region W} (h : ∀ w, A w ↔ B w) : A = B :=
  funext fun w => propext (h w)

def full : Region W := fun _ => True
def empty : Region W := fun _ => False
def inter (A B : Region W) : Region W := fun w => A w ∧ B w
def union (A B : Region W) : Region W := fun w => A w ∨ B w

namespace Frame
variable (F : Frame W)
def Up (A : Region W) := ∀ {u v}, F.le u v → A u → A v
def prod (A B : Region W) : Region W := fun w =>
  ∃ u v, F.edge u v w ∧ A u ∧ B v
def arrow (A B : Region W) : Region W := fun w =>
  ∀ u v, F.edge w u v → A u → B v

theorem output_left (e : F.edge u v w) : F.le u w :=
  F.unit.mp (F.mono (F.least v) (F.refl u) (F.refl w) (F.swap e))

theorem root_edge (w : W) : F.edge F.g w w := F.unit.mpr (F.refl w)

theorem prod_comm (A B : Region W) : F.prod A B = F.prod B A := by
  apply region_ext; intro w
  constructor <;> rintro ⟨u, v, e, a, b⟩ <;> exact ⟨v, u, F.swap e, b, a⟩

theorem prod_assoc (A B C : Region W) :
    F.prod (F.prod A B) C = F.prod A (F.prod B C) := by
  apply region_ext; intro w
  constructor
  · rintro ⟨m,c,e,⟨a,b,h,ha,hb⟩,hc⟩
    obtain ⟨k,hk,hw⟩ := F.assoc.mp ⟨m,h,e⟩
    exact ⟨a,k,hw,ha,b,c,hk,hb,hc⟩
  · rintro ⟨a,k,e,ha,⟨b,c,h,hb,hc⟩⟩
    obtain ⟨m,hm,hw⟩ := F.assoc.mpr ⟨k,h,e⟩
    exact ⟨m,c,hw,⟨a,b,hm,ha,hb⟩,hc⟩

theorem prod_mono {A B C D : Region W} (ac : Sub A C) (bd : Sub B D) :
    Sub (F.prod A B) (F.prod C D) := by
  rintro w ⟨u,v,e,ha,hb⟩
  exact ⟨u,v,e,ac _ ha,bd _ hb⟩

theorem prod_unit {A : Region W} (up : F.Up A) : F.prod A full = A := by
  apply region_ext; intro w
  constructor
  · rintro ⟨u,v,e,ha,_⟩; exact up (F.output_left e) ha
  · intro h; exact ⟨w,F.g,F.swap (F.root_edge w),h,True.intro⟩

theorem prod_up (A B : Region W) : F.Up (F.prod A B) := by
  rintro _ _ h ⟨u,v,e,ha,hb⟩
  exact ⟨u,v,F.mono (F.refl _) (F.refl _) h e,ha,hb⟩

theorem arrow_up (A B : Region W) : F.Up (F.arrow A B) := by
  intro w z wz h u v e; exact h u v (F.mono wz (F.refl _) (F.refl _) e)

theorem residuation {A B C : Region W} : Sub (F.prod A B) C ↔ Sub A (F.arrow B C) := by
  constructor
  · intro h w ha u v e hb; exact h v ⟨w,u,e,ha,hb⟩
  · rintro h w ⟨u,v,e,ha,hb⟩; exact h u ha v w e hb

theorem root_arrow {A B : Region W} (up : F.Up B) :
    F.arrow A B F.g ↔ Sub A B := by
  constructor
  · intro h w; exact h w w (F.root_edge w)
  · intro h u v e a; exact up (F.unit.mp e) (h u a)

theorem star_edge (w : W) : F.edge w (F.star w) (F.star F.g) :=
  F.rotate (F.swap (F.root_edge w))

theorem neg_iff {A : Region W} (up : F.Up A) (w : W) :
    F.arrow A empty w ↔ ¬ A (F.star w) := by
  constructor
  · intro h ha; exact h _ _ (F.star_edge w) ha
  · intro h u v e a
    have t := F.reverse (F.output_left (F.rotate e))
    rw [F.invol] at t
    exact h (up t a)

theorem neg_neg {A : Region W} (up : F.Up A) (w : W) :
    F.arrow (F.arrow A empty) empty w ↔ A w := by
  rw [F.neg_iff (F.arrow_up _ _), F.neg_iff up, F.invol, Classical.not_not]

theorem fusion {A B : Region W} (b : F.Up B) :
    F.arrow (F.arrow A (F.arrow B empty)) empty = F.prod A B := by
  apply region_ext; intro w
  rw [F.neg_iff (F.arrow_up _ _)]
  constructor
  · intro hn
    apply Classical.byContradiction
    intro miss
    apply hn
    intro u v e hu
    apply (F.neg_iff b _).mpr
    intro hb
    have h := F.rotate (F.swap e)
    rw [F.invol] at h
    exact miss ⟨u,F.star v,h,hu,hb⟩
  · rintro ⟨u,v,e,hu,hv⟩ h
    have z := h u (F.star v) (F.swap (F.rotate e)) hu
    have neg := (F.neg_iff b _).mp z
    rw [F.invol] at neg
    exact neg hv

theorem root_global {A : Region W} (up : F.Up A) : A F.g ↔ ∀ w, A w :=
  ⟨fun h w => up (F.least w) h, fun h => h _⟩

end Frame
end CK
