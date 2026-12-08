import TransparentTruthForCK.Twist
import TransparentTruthForCK.Maximal

namespace CK
namespace ResiduatedLattice
variable (B : ResiduatedLattice L)
theorem meet_left (a b : L) : B.le (B.meet a b) a := (B.glb.mp (B.refl _)).1
theorem meet_right (a b : L) : B.le (B.meet a b) b := (B.glb.mp (B.refl _)).2
theorem join_left (a b : L) : B.le a (B.join a b) := (B.lub.mp (B.refl _)).1
theorem join_right (a b : L) : B.le b (B.join a b) := (B.lub.mp (B.refl _)).2
theorem meet_mono {a b c d : L} (ac : B.le a c) (bd : B.le b d) :
    B.le (B.meet a b) (B.meet c d) := B.glb.mpr
  ⟨B.trans (B.meet_left _ _) ac,B.trans (B.meet_right _ _) bd⟩

structure Filter (S : Region L) : Prop where
  unit : S B.one
  up : ∀ {a b}, B.le a b → S a → S b
  meet : ∀ {a b}, S a → S b → S (B.meet a b)

structure Ideal (S : Region L) : Prop where
  zero : S B.zero
  down : ∀ {a b}, B.le a b → S b → S a
  join : ∀ {a b}, S a → S b → S (B.join a b)

structure PrimeFilter where
  carrier : Region L
  filter : B.Filter carrier
  proper : ¬ carrier B.zero
  prime : ∀ a b, carrier (B.join a b) → carrier a ∨ carrier b

def principalFilter (a : L) : B.Filter (B.le a) where
  unit := B.greatest _
  up h k := B.trans k h
  meet h k := B.glb.mpr ⟨h,k⟩

def principalIdeal (b : L) : B.Ideal (fun a => B.le a b) where
  zero := B.least _
  down := B.trans
  join h k := B.lub.mpr ⟨h,k⟩

private def adjoin (s : Region L) (a : L) : Region L :=
  fun x => ∃ f, s f ∧ B.le (B.meet f a) x

private theorem adjoin_filter {s : Region L} (hs : B.Filter s) (a : L) : B.Filter (B.adjoin s a) where
  unit := ⟨B.one,hs.unit,B.greatest _⟩
  up h := fun ⟨f,hf,v⟩ => ⟨f,hf,B.trans v h⟩
  meet := by
    rintro x y ⟨f,hf,fx⟩ ⟨g,hg,gy⟩
    exact ⟨B.meet f g,hs.meet hf hg,B.glb.mpr
      ⟨B.trans (B.meet_mono (B.meet_left _ _) (B.refl _)) fx,
       B.trans (B.meet_mono (B.meet_right _ _) (B.refl _)) gy⟩⟩

/-- Separation of a filter and a disjoint ideal by a proper prime lattice filter. -/
theorem separate
    (dist : ∀ x a b, B.meet x (B.join a b) = B.join (B.meet x a) (B.meet x b))
    {s i : Region L} (hs : B.Filter s) (hi : B.Ideal i) (dis : ∀ a, s a → ¬ i a) :
    ∃ F : B.PrimeFilter, Sub s F.carrier ∧ ∀ a, F.carrier a → ¬ i a := by
  classical
  let Good (t : Region L) := B.Filter t ∧ Sub s t ∧ ∀ a, t a → ¬ i a
  let P (t : Region L) := t = empty ∨ Good t
  have valid (t : Region L) (pt : P t) (a : L) (v : t a) : Good t := by
    rcases pt with eq | ok
    · exact (eq ▸ v : empty a).elim
    · exact ok
  obtain ⟨m,pm,maximal⟩ := Maximal.exists_maximal P (by
    intro H all chain
    by_cases existsWorld : ∃ t a, H t ∧ t a
    · obtain ⟨t,a,ht,av⟩ := existsWorld
      have gt := valid t (all t ht) a av
      apply Or.inr
      refine ⟨⟨⟨t,ht,gt.1.unit⟩,?_,?_⟩,fun x sx => ⟨t,ht,gt.2.1 x sx⟩,?_⟩
      · rintro x y xy ⟨u,hu,xu⟩
        exact ⟨u,hu,(valid u (all u hu) x xu).1.up xy xu⟩
      · rintro x y ⟨u,hu,xu⟩ ⟨v,hv,yv⟩
        rcases chain u hu v hv with uv | vu
        · exact ⟨v,hv,(valid v (all v hv) y yv).1.meet (uv x xu) yv⟩
        · exact ⟨u,hu,(valid u (all u hu) x xu).1.meet xu (vu y yv)⟩
      · rintro x ⟨u,hu,xu⟩; exact (valid u (all u hu) x xu).2.2 x xu
    · apply Or.inl; apply region_ext; intro a
      exact ⟨fun ⟨t,ht,h⟩ => existsWorld ⟨t,a,ht,h⟩,False.elim⟩)
  have gm : Good m := by
    rcases pm with eq | h
    · subst m
      have sm := maximal s (Or.inr ⟨hs,fun _ => id,dis⟩) (fun _ => False.elim)
      exact (sm _ hs.unit).elim
    · exact h
  have obstruction (a : L) (na : ¬ m a) : ∃ f, m f ∧ i (B.meet f a) := by
    apply Classical.byContradiction; intro no
    have inc : Sub m (B.adjoin m a) := fun x hx => ⟨x,hx,B.meet_left _ _⟩
    have ext : Good (B.adjoin m a) :=
      ⟨B.adjoin_filter gm.1 a,fun x hx => inc x (gm.2.1 x hx),
        fun _ ⟨f,hf,fx⟩ ix => no ⟨f,hf,hi.down fx ix⟩⟩
    exact na (maximal _ (Or.inr ext) inc a ⟨B.one,gm.1.unit,B.meet_right _ _⟩)
  refine ⟨⟨m,gm.1,fun h => gm.2.2 _ h hi.zero,?_⟩,gm.2⟩
  intro a b ab
  by_cases ma : m a
  · exact Or.inl ma
  apply Or.inr; apply Classical.byContradiction; intro mb
  obtain ⟨f,hf,fi⟩ := obstruction a ma
  obtain ⟨g,hg,gi⟩ := obstruction b mb
  let c := B.meet f g
  have bad : i (B.meet c (B.join a b)) := by
    rw [dist]
    exact hi.join (hi.down (B.meet_mono (B.meet_left _ _) (B.refl _)) fi)
      (hi.down (B.meet_mono (B.meet_right _ _) (B.refl _)) gi)
  exact gm.2.2 _ (gm.1.meet (gm.1.meet hf hg) ab) bad

end ResiduatedLattice
end CK
