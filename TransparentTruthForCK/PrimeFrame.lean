import TransparentTruthForCK.PrimeFilter
import TransparentTruthForCK.Representation

namespace CK
namespace ResiduatedLattice
variable (B : ResiduatedLattice L)

def neg (a : L) := B.arrow a B.zero

structure FrameHypotheses : Prop where
  nontrivial : B.one ≠ B.zero
  unitPrime : ∀ a b, B.join a b = B.one → a = B.one ∨ b = B.one
  invol : ∀ a, B.neg (B.neg a) = a
  distrib : ∀ x a b, B.meet x (B.join a b) = B.join (B.meet x a) (B.meet x b)

theorem tensor_zero (a : L) : B.tensor a B.zero = B.zero := by
  apply B.antisymm _ (B.least _)
  have h := B.mono (B.greatest a) (B.refl B.zero)
  rwa [B.unit] at h

theorem tensor_join (x a b : L) :
    B.tensor x (B.join a b) = B.join (B.tensor x a) (B.tensor x b) := by
  apply B.antisymm
  · apply B.resid.mpr; apply B.lub.mpr
    exact ⟨B.resid.mp (B.join_left _ _), B.resid.mp (B.join_right _ _)⟩
  · exact B.lub.mpr ⟨B.mono (B.refl _) (B.join_left _ _),B.mono (B.refl _) (B.join_right _ _)⟩

theorem neg_elim (a : L) : B.le (B.tensor a (B.neg a)) B.zero := B.resid.mpr (B.refl _)
theorem neg_anti {a b : L} (ab : B.le a b) : B.le (B.neg b) (B.neg a) :=
  B.resid.mp (B.trans (B.mono ab (B.refl _)) (B.neg_elim b))

theorem neg_one : B.neg B.one = B.zero :=
  B.antisymm (by simpa only [B.unit] using B.neg_elim B.one) (B.least _)

theorem neg_join (a b : L) : B.neg (B.join a b) = B.meet (B.neg a) (B.neg b) := by
  apply B.antisymm (B.glb.mpr ⟨B.neg_anti (B.join_left _ _),B.neg_anti (B.join_right _ _)⟩)
  apply B.resid.mp
  rw [B.comm,B.tensor_join]
  apply B.lub.mpr
  constructor
  · rw [B.comm]; exact B.resid.mpr (B.meet_left _ _)
  · rw [B.comm]; exact B.resid.mpr (B.meet_right _ _)

theorem neg_meet (H : B.FrameHypotheses) (a b : L) :
    B.neg (B.meet a b) = B.join (B.neg a) (B.neg b) := by
  have h := congrArg B.neg (B.neg_join (B.neg a) (B.neg b))
  simpa only [H.invol] using h.symm

namespace PrimeFilter
variable {B : ResiduatedLattice L}

@[ext] theorem ext {F G : B.PrimeFilter} (h : F.carrier = G.carrier) : F = G := by
  cases F; cases G; cases h; rfl

def root (H : B.FrameHypotheses) : B.PrimeFilter where
  carrier := (· = B.one)
  filter := ⟨rfl,fun h eq => B.antisymm (B.greatest _) (eq ▸ h),
    fun x y => B.antisymm (B.greatest _) (B.glb.mpr ⟨x ▸ B.refl _,y ▸ B.refl _⟩)⟩
  proper := Ne.symm H.nontrivial
  prime := H.unitPrime

def star (H : B.FrameHypotheses) (F : B.PrimeFilter) : B.PrimeFilter where
  carrier a := ¬ F.carrier (B.neg a)
  filter := by
    refine ⟨by rw [B.neg_one]; exact F.proper,fun ab na nb => na (F.filter.up (B.neg_anti ab) nb),?_⟩
    intro a b na nb mem
    rw [B.neg_meet H] at mem
    exact (F.prime _ _ mem).elim na nb
  proper := by
    have h : B.neg B.zero = B.one := by rw [← B.neg_one,H.invol]
    exact fun n => n (h ▸ F.filter.unit)
  prime := by
    intro a b no
    rw [B.neg_join] at no
    by_cases h : F.carrier (B.neg a)
    · exact Or.inr (fun k => no (F.filter.meet h k))
    · exact Or.inl h

def edge (F G H : B.PrimeFilter) := ∀ a, F.carrier a → ∀ b, G.carrier b → H.carrier (B.tensor a b)

theorem swap_edge {F G H : B.PrimeFilter} (e : edge F G H) : edge G F H :=
  fun a ha b hb => B.comm b a ▸ e b hb a ha

private def productFilter (F G : B.PrimeFilter) : Region L :=
  fun t => ∃ a, F.carrier a ∧ ∃ b, G.carrier b ∧ B.le (B.tensor a b) t

private theorem product_filter (F G : B.PrimeFilter) : B.Filter (productFilter F G) where
  unit := ⟨_,F.filter.unit,_,G.filter.unit,B.greatest _⟩
  up := fun h ⟨a,fa,b,gb,k⟩ => ⟨a,fa,b,gb,B.trans k h⟩
  meet := by
    rintro x y ⟨a,fa,b,gb,lo⟩ ⟨c,fc,d,gd,hi⟩
    exact ⟨_,F.filter.meet fa fc,_,G.filter.meet gb gd,
      B.glb.mpr ⟨B.trans (B.mono (B.meet_left _ _) (B.meet_left _ _)) lo,
        B.trans (B.mono (B.meet_right _ _) (B.meet_right _ _)) hi⟩⟩

private def avoid (F : B.PrimeFilter) (J : Region L) : Region L :=
  fun t => ∃ a, F.carrier a ∧ J (B.tensor a t)

private theorem avoid_ideal (F : B.PrimeFilter) {J : Region L} (j : B.Ideal J) :
    B.Ideal (avoid F J) where
  zero := ⟨B.one,F.filter.unit,by rw [B.unit]; exact j.zero⟩
  down := fun h ⟨a,fa,k⟩ => ⟨a,fa,j.down (B.mono (B.refl _) h) k⟩
  join := by
    rintro x y ⟨a,fa,ax⟩ ⟨b,fb,by'⟩
    refine ⟨_,F.filter.meet fa fb,?_⟩
    rw [B.tensor_join]
    exact j.join (j.down (B.mono (B.meet_left _ _) (B.refl _)) ax)
      (j.down (B.mono (B.meet_right _ _) (B.refl _)) by')

private theorem complement_ideal (F : B.PrimeFilter) : B.Ideal (fun a => ¬ F.carrier a) :=
  ⟨F.proper,fun ab h fa => h (F.filter.up ab fa),
   fun hx hy h => (F.prime _ _ h).elim hx hy⟩

private theorem regroup (H : B.FrameHypotheses) {F G J T : B.PrimeFilter}
    (h : ∀ a, F.carrier a → ∀ b, G.carrier b → ∀ c, J.carrier c → T.carrier (B.tensor a (B.tensor b c))) :
    ∃ N, edge G J N ∧ edge F N T := by
  obtain ⟨N,inc,dis⟩ := B.separate H.distrib (product_filter G J) (avoid_ideal F (complement_ideal T))
    (by rintro x ⟨b,gb,c,jc,bc⟩ ⟨a,fa,no⟩
        exact no (T.filter.up (B.mono (B.refl _) bc) (h a fa b gb c jc)))
  exact ⟨N,fun b gb c jc => inc _ ⟨b,gb,c,jc,B.refl _⟩,
    fun a fa x nx => Classical.byContradiction (fun no => dis x nx ⟨a,fa,no⟩)⟩

def frame (H : B.FrameHypotheses) : Frame B.PrimeFilter where
  le F G := Sub F.carrier G.carrier
  g := root H
  star := star H
  edge := edge
  refl := fun _ _ => id
  trans := fun h k a v => k a (h a v)
  antisymm := fun h k => ext (region_ext fun a => ⟨h a,k a⟩)
  least := fun F a eq => eq ▸ F.filter.unit
  invol := fun F => ext (region_ext fun a => by
    change (¬ ¬ F.carrier (B.neg (B.neg a))) ↔ F.carrier a
    rw [H.invol,Classical.not_not])
  reverse := fun h a v na => v (h (B.neg a) na)
  unit := by
    intro F G
    constructor
    · intro e a fa; simpa only [B.unit] using e B.one rfl a fa
    · rintro sub a (rfl : a = B.one) b fb; rw [B.unit]; exact sub b fb
  swap := swap_edge
  rotate := by
    intro F G T e a fa c nc bad
    apply nc
    apply T.filter.up _ (e a fa _ bad)
    apply B.resid.mp
    rw [← B.assoc,B.comm c a]; apply B.neg_elim
  mono := fun fa gb hc e x fx y gy => hc _ (e x (fa x fx) y (gb y gy))
  assoc := by
    intro F G J T
    constructor
    · rintro ⟨M,e,f⟩
      apply regroup H
      intro a fa b gb c jc; rw [← B.assoc]; exact f _ (e _ fa _ gb) _ jc
    · rintro ⟨M,e,f⟩
      obtain ⟨N,p,q⟩ := regroup H (F := J) (G := F) (J := G) (T := T)
        (fun c jc a fa b gb => by
          rw [B.comm c,B.assoc,B.comm b]; exact f _ fa _ ((swap_edge e) _ jc _ gb))
      exact ⟨N,p,swap_edge q⟩

theorem arrow_test (H : B.FrameHypotheses) (F : B.PrimeFilter) (a b : L) :
    F.carrier (B.arrow a b) ↔ ∀ G T, edge F G T → G.carrier a → T.carrier b := by
  constructor
  · intro h G T e ga
    apply T.filter.up _ (e _ h _ ga)
    rw [B.comm]; exact B.resid.mpr (B.refl _)
  · intro test; apply Classical.byContradiction; intro no
    let J := fun x => B.le x b
    obtain ⟨G,ga,ad⟩ := B.separate H.distrib (B.principalFilter a)
      (avoid_ideal F (B.principalIdeal b)) (by
        rintro t at' ⟨f,ff,h⟩
        apply no; apply F.filter.up _ ff
        apply B.resid.mp; rw [B.comm]; exact B.trans (B.mono (B.refl _) at') h)
    obtain ⟨T,inc,bd⟩ := B.separate H.distrib (product_filter F G)
      (B.principalIdeal b) (by rintro t ⟨f,ff,g,gg,fg⟩ tb
                               exact ad _ gg ⟨f,ff,B.trans fg tb⟩)
    exact bd b (test G T (fun f ff g gg => inc _ ⟨f,ff,g,gg,B.refl _⟩) (ga a (B.refl _))) (B.refl _)

def representation (H : B.FrameHypotheses) : FinitaryRepresentation B.toFinitaryOps B.le B.PrimeFilter where
  frame := frame H
  ext := fun a F => F.carrier a
  order := by
    intro a b
    constructor
    · intro inc; apply Classical.byContradiction; intro no
      obtain ⟨F,fa,nb⟩ := B.separate H.distrib (B.principalFilter a) (B.principalIdeal b)
        (fun _ h k => no (B.trans h k))
      exact nb _ (inc F (fa a (B.refl _))) (B.refl b)
    · exact fun ab F fa => F.filter.up ab fa
  up := fun a _ _ h => h a
  zero := region_ext fun F => ⟨F.proper,False.elim⟩
  one := region_ext fun F => ⟨fun _ => trivial,fun _ => F.filter.unit⟩
  meet := fun a b => region_ext fun F => ⟨fun h => ⟨F.filter.up (B.meet_left a b) h,F.filter.up (B.meet_right a b) h⟩,
    fun ⟨fa,fb⟩ => F.filter.meet fa fb⟩
  join := fun a b => region_ext fun F => ⟨F.prime a b,fun h => h.elim (F.filter.up (B.join_left a b)) (F.filter.up (B.join_right a b))⟩
  arrow := fun a b => region_ext fun F => arrow_test H F a b
  root := fun _ => Iff.rfl

end PrimeFilter
end ResiduatedLattice
end CK
