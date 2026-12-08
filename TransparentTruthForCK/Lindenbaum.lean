import TransparentTruthForCK.HenkinTheory
import TransparentTruthForCK.AlgebraQuotient
import TransparentTruthForCK.PrimeFrame

namespace CK.Henkin

namespace From
variable {Γ : Theory} {a b c : Sent} {Δ : List Sent}
theorem unpack (d : From Γ (Form.fusion a b :: Δ) c) : From Γ (a :: b :: Δ) c :=
  cut (fusionI (ident (a := a)) (ident (a := b))) d

theorem impUse (d : From Γ Δ (Form.impl a b)) : From Γ (a :: Δ) b :=
  (mp d (ident (a := a))).exchange List.perm_append_comm

theorem top : From Γ [] Form.top := direct (fun _ _ => .topI)
theorem andLeft : From Γ [Form.conj a b] a := direct (fun _ _ => .andL .ident)
theorem andRight : From Γ [Form.conj a b] b := direct (fun _ _ => .andR .ident)
end From

def presentation (Γ : Theory) : PreLattice Sent where
  zero := Form.bot
  one := Form.top
  meet := Form.conj
  join := Form.disj
  arrow := Form.impl
  tensor := Form.fusion
  le a b := From Γ [a] b
  refl _ := From.ident
  trans := From.follow
  least _ := From.direct fun _ _ => .botE .ident
  greatest _ := From.top.weak
  comm a b := From.fusionE ((From.fusionI (From.ident (a := b)) (From.ident (a := a))).exchange (.swap ..))
  unit a := ⟨From.fusionE From.ident.weak,From.fusionI From.top From.ident⟩
  assoc a b c := by
    constructor
    · apply From.fusionE
      apply From.fusionE
      exact From.fusionI From.ident (From.fusionI From.ident From.ident)
    · apply From.fusionE
      apply From.exchange (.swap ..)
      apply From.fusionE
      exact (From.fusionI (From.fusionI (From.ident (a := a)) (From.ident (a := b)))
        (From.ident (a := c))).exchange (List.perm_append_comm (l₁ := [a]) (l₂ := [b,c]))
  mono l r := From.fusionE (From.fusionI l r)
  resid := ⟨fun h => From.impI (From.unpack h),fun h => From.fusionE (From.impUse h)⟩
  glb := ⟨fun h => ⟨h.follow From.andLeft,h.follow From.andRight⟩,fun ⟨l,r⟩ => From.andI l r⟩
  lub := ⟨fun h => ⟨From.leftJoin.follow h,From.rightJoin.follow h⟩,fun ⟨l,r⟩ => From.orE l r⟩

namespace WitnessTheory
variable (V : WitnessTheory)
abbrev P := presentation V.mem
abbrev L := V.P.Carrier
noncomputable abbrev algebra := V.P.lattice
def val (a : Sent) : V.L := V.P.embed a

theorem val_le {a b : Sent} : V.algebra.le (V.val a) (V.val b) ↔ From V.mem [a] b := Iff.rfl
@[simp] theorem val_meet (a b : Sent) : V.algebra.meet (V.val a) (V.val b) = V.val (Form.conj a b) :=
  V.P.binary_meet a b
@[simp] theorem val_join (a b : Sent) : V.algebra.join (V.val a) (V.val b) = V.val (Form.disj a b) :=
  V.P.binary_join a b
@[simp] theorem val_arrow (a b : Sent) : V.algebra.arrow (V.val a) (V.val b) = V.val (Form.impl a b) :=
  V.P.binary_arrow a b
theorem val_top (a : Sent) : V.val a = V.algebra.one ↔ V.mem a := by
  constructor
  · intro h
    have p := (V.P.mk_eq.mp h).2
    exact V.closed _ (From.top.follow p)
  · intro h
    exact V.P.mk_eq.mpr ⟨V.P.greatest _,(From.axiomOf h).weak⟩

theorem compare {a b : Sent} : From V.mem [a] b ↔ V.mem (Form.impl a b) :=
  ⟨fun h => V.closed _ h.impI,fun h => (From.axiomOf h).impUse⟩

theorem frameLaws {b : Sent} (miss : ¬ V.mem b) : V.algebra.FrameHypotheses where
  nontrivial h := by
    have bottom : V.mem Form.bot := (V.val_top _).mp h.symm
    exact miss (V.closed _ ((From.axiomOf bottom).follow (V.P.least b)))
  unitPrime := by
    rintro ⟨a⟩ ⟨c⟩
    change V.algebra.join (V.val a) (V.val c) = _ → _
    rw [V.val_join,V.val_top]
    exact fun h => (V.prime _ _ h).imp (V.val_top _).mpr (V.val_top _).mpr
  invol := by
    rintro ⟨a⟩
    change V.algebra.arrow (V.algebra.arrow (V.val a) (V.val Form.bot)) (V.val Form.bot) = V.val a
    rw [V.val_arrow,V.val_arrow]
    apply V.P.mk_eq.mpr
    exact ⟨From.direct (fun _ _ => .dne .ident),From.direct (fun _ _ => .impI (.mp (Δ := [_]) .ident .ident))⟩
  distrib := by
    rintro ⟨a⟩ ⟨b⟩ ⟨c⟩
    change V.algebra.meet (V.val a) (V.algebra.join (V.val b) (V.val c)) =
      V.algebra.join (V.algebra.meet (V.val a) (V.val b)) (V.algebra.meet (V.val a) (V.val c))
    simp only [V.val_join,V.val_meet]
    apply V.P.mk_eq.mpr
    refine ⟨From.direct (fun _ _ => .distrib .ident),?_⟩
    apply From.orE
    · exact From.andI From.andLeft (From.andRight.follow From.leftJoin)
    · exact From.andI From.andLeft (From.andRight.follow From.rightJoin)

end WitnessTheory
end CK.Henkin
