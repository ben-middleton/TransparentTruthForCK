import TransparentTruthForCK.SentenceValues

namespace CK

structure DistributiveBounds (O : ValueOps K) (le : K → K → Prop) : Prop where
  sup : ∀ {f a}, le (O.supremum f) a ↔ ∀ i, le (f i) a
  inf : ∀ {f a}, le a (O.infimum f) ↔ ∀ i, le a (f i)
  meet_sup : ∀ a f, O.meet a (O.supremum f) = O.supremum (fun i => O.meet a (f i))
  join_inf : ∀ a f, O.join a (O.infimum f) = O.infimum (fun i => O.join a (f i))

/-- The propositional part of the paper's representation by prime filters. -/
structure FinitaryRepresentation (O : FinitaryOps K) (le : K → K → Prop) (W : Type) where
  frame : Frame W
  ext : K → Region W
  order : ∀ a b, Sub (ext a) (ext b) ↔ le a b
  up : ∀ a, frame.Up (ext a)
  zero : ext O.zero = empty
  one : ext O.one = full
  meet : ∀ a b, ext (O.meet a b) = inter (ext a) (ext b)
  join : ∀ a b, ext (O.join a b) = union (ext a) (ext b)
  arrow : ∀ a b, ext (O.arrow a b) = frame.arrow (ext a) (ext b)
  root : ∀ a, ext a frame.g ↔ a = O.one

namespace FinitaryRepresentation
variable {O : FinitaryOps K} {le : K → K → Prop} (R : FinitaryRepresentation O le W)
def basic (p q : K) : Region W := fun w => R.ext p w ∧ ¬ R.ext q w

def topology : Topology W := Topology.ofBasis (fun i : K × K => R.basic i.1 i.2)
  (fun w => ⟨(O.one,O.zero),by simp [basic,R.one,R.zero,full,empty]⟩)
  (by
    rintro ⟨p,q⟩ ⟨a,c⟩ w b d
    have both (v : W) : R.basic (O.meet p a) (O.join q c) v ↔ R.basic p q v ∧ R.basic a c v := by
      simp only [basic,R.meet,R.join,inter,union,not_or]
      exact ⟨fun ⟨⟨hp,ha⟩,hq,hc⟩ => ⟨⟨hp,hq⟩,ha,hc⟩,
        fun ⟨⟨hp,hq⟩,ha,hc⟩ => ⟨⟨hp,ha⟩,hq,hc⟩⟩
    exact ⟨(_, _),(both w).mpr ⟨b,d⟩,fun v => (both v).mp⟩)

theorem basic_open (p q : K) : R.topology.IsOpen (R.basic p q) :=
  fun _ h => ⟨(p,q),h,fun _ => id⟩

theorem ext_open (p : K) : R.topology.IsOpen (R.ext p) := by
  intro w h
  exact ⟨(p,O.zero),⟨h,by rw [R.zero]; exact id⟩,fun _ b => b.1⟩

theorem ext_closed (q : K) : R.topology.Closed (R.ext q) := by
  intro w h
  exact ⟨(O.one,q),⟨by rw [R.one]; trivial,h⟩,fun _ b => b.2⟩

include R in
private theorem reflexive (a : K) : le a a := (R.order _ _).mp (fun _ => id)

/-- A specified join preserved by finite meets is represented by closure. -/
theorem distributive_join_ext {I : Type} (f : I → K) (e : K)
    (upper : ∀ i, le (f i) e)
    (distrib : ∀ p q, (∀ i, le (O.meet p (f i)) q) → le (O.meet p e) q) :
    R.ext e = exRegion R.topology (fun i => R.ext (f i)) := by
  apply region_ext; intro w
  constructor
  · intro h U op uw
    obtain ⟨⟨p,q⟩,⟨pw,nqw⟩,sub⟩ := op w uw
    apply Classical.byContradiction; intro miss
    have cmp (i : I) : le (O.meet p (f i)) q := by
      apply (R.order _ _).mp
      rw [R.meet]
      rintro v ⟨pv,fv⟩
      apply Classical.byContradiction; intro nqv
      exact miss ⟨v,sub v ⟨pv,nqv⟩,i,fv⟩
    have whole := distrib p q cmp
    have atw := (R.order _ _).mpr whole
    rw [R.meet] at atw
    exact nqw (atw w ⟨pw,h⟩)
  · apply R.topology.closure_sub (R.ext_closed _)
    rintro v ⟨i,h⟩
    exact (R.order _ _).mpr (upper i) v h

/-- A specified meet preserved by finite joins is represented by interior. -/
theorem distributive_meet_ext {I : Type} (f : I → K) (e : K)
    (lower : ∀ i, le e (f i))
    (distrib : ∀ p q, (∀ i, le p (O.join q (f i))) → le p (O.join q e)) :
    R.ext e = allRegion R.topology (fun i => R.ext (f i)) := by
  apply region_ext; intro w
  constructor
  · apply R.topology.sub_interior (R.ext_open _)
    intro v h i
    exact (R.order _ _).mpr (lower i) v h
  · rintro ⟨U,op,uw,sub⟩
    obtain ⟨⟨p,q⟩,⟨pw,nqw⟩,bu⟩ := op w uw
    have cmp (i : I) : le p (O.join q (f i)) := by
      apply (R.order _ _).mp
      rw [R.join]
      intro v pv
      by_cases qv : R.ext q v
      · exact Or.inl qv
      · exact Or.inr (sub v (bu v ⟨pv,qv⟩) i)
    have whole := distrib p q cmp
    have atw := (R.order _ _).mpr whole w pw
    rw [R.join] at atw
    exact atw.resolve_left nqw

end FinitaryRepresentation

namespace FinitaryRepresentation
variable {O : ValueOps K} {le : K → K → Prop}
  (R : FinitaryRepresentation O.toFinitaryOps le W)

theorem supremum_ext (D : DistributiveBounds O le) (f : Nat → K) :
    R.ext (O.supremum f) = exRegion R.topology (fun i => R.ext (f i)) :=
  R.distributive_join_ext f _ (D.sup.mp (R.reflexive _)) (fun p q h => by
    change le (O.meet p (O.supremum f)) q
    rw [D.meet_sup]
    exact D.sup.mpr h)

theorem infimum_ext (D : DistributiveBounds O le) (f : Nat → K) :
    R.ext (O.infimum f) = allRegion R.topology (fun i => R.ext (f i)) :=
  R.distributive_meet_ext f _ (D.inf.mp (R.reflexive _)) (fun p q h => by
    change le p (O.join q (O.infimum f))
    rw [D.join_inf]
    exact D.inf.mpr h)

def toRepresentation (D : DistributiveBounds O le) : Representation O W where
  frame := R.frame
  ext := R.ext
  topology := R.topology
  up := R.up
  isOpen := R.ext_open
  closed := R.ext_closed
  zero := R.zero
  one := R.one
  meet := R.meet
  join := R.join
  arrow := R.arrow
  root := R.root
  infimum := R.infimum_ext D
  supremum := R.supremum_ext D
end FinitaryRepresentation
end CK
