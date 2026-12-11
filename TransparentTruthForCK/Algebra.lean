import Std

namespace CK

/-- Propositional operations, independent of the existence of infinite bounds. -/
structure FinitaryOps (K : Type) where
  zero : K
  one : K
  meet : K → K → K
  join : K → K → K
  arrow : K → K → K

/-- Operations used by the simultaneous sentence equations. -/
structure ValueOps (K : Type) extends FinitaryOps K where
  infimum : (Nat → K) → K
  supremum : (Nat → K) → K

/-- An integral commutative residuated lattice. -/
structure ResiduatedLattice (L : Type) extends FinitaryOps L where
  tensor : L → L → L
  le : L → L → Prop
  refl : ∀ a, le a a
  trans : ∀ {a b c}, le a b → le b c → le a c
  antisymm : ∀ {a b}, le a b → le b a → a = b
  least : ∀ a, le zero a
  greatest : ∀ a, le a one
  comm : ∀ a b, tensor a b = tensor b a
  unit : ∀ a, tensor one a = a
  assoc : ∀ a b c, tensor (tensor a b) c = tensor a (tensor b c)
  mono : ∀ {a b c d}, le a b → le c d → le (tensor a c) (tensor b d)
  resid : ∀ {a b c}, le (tensor a b) c ↔ le b (arrow a c)
  glb : ∀ {a b c}, le c (meet a b) ↔ le c a ∧ le c b
  lub : ∀ {a b c}, le (join a b) c ↔ le a c ∧ le b c

def ResiduatedLattice.neg (B : ResiduatedLattice L) (a : L) := B.arrow a B.zero

/-- An integral commutative residuated lattice with countable bounds. -/
structure PositiveAlgebra (L : Type) extends ValueOps L, ResiduatedLattice L where
  countableGlb : ∀ {a f}, le a (infimum f) ↔ ∀ k, le a (f k)
  countableLub : ∀ {a f}, le (supremum f) a ↔ ∀ k, le (f k) a

structure DistributiveBounds (O : ValueOps K) (le : K → K → Prop) : Prop where
  sup : ∀ {f a}, le (O.supremum f) a ↔ ∀ i, le (f i) a
  inf : ∀ {f a}, le a (O.infimum f) ↔ ∀ i, le a (f i)
  meet_sup : ∀ a f, O.meet a (O.supremum f) = O.supremum (fun i => O.meet a (f i))
  join_inf : ∀ a f, O.join a (O.infimum f) = O.infimum (fun i => O.join a (f i))

namespace ResiduatedLattice
variable (B : ResiduatedLattice L)
theorem meet_left (a b : L) : B.le (B.meet a b) a := (B.glb.mp (B.refl _)).1
theorem meet_right (a b : L) : B.le (B.meet a b) b := (B.glb.mp (B.refl _)).2
theorem join_left (a b : L) : B.le a (B.join a b) := (B.lub.mp (B.refl _)).1
theorem join_right (a b : L) : B.le b (B.join a b) := (B.lub.mp (B.refl _)).2
theorem meet_mono {a b c d : L} (ac : B.le a c) (bd : B.le b d) :
    B.le (B.meet a b) (B.meet c d) := B.glb.mpr
  ⟨B.trans (B.meet_left _ _) ac,B.trans (B.meet_right _ _) bd⟩
end ResiduatedLattice

namespace PositiveAlgebra
inductive BinaryOp where | meet | join | tensor | arrow

def BinaryOp.apply (op : BinaryOp) (B : PositiveAlgebra L) : L → L → L :=
  match op with
  | .meet => B.meet
  | .join => B.join
  | .tensor => B.tensor
  | .arrow => B.arrow
end PositiveAlgebra
end CK
