import TransparentTruthForCK.AlgebraQuotient

namespace CK.Coefficients

structure Indices (I K : Type) where
  key : I → K
  injective : ∀ {i j}, key i = key j → i = j

/-- Indexed bounds are supplied for every index set that embeds in K. -/
structure IndexedAlgebra (K H : Type) where
  base : PositiveAlgebra H
  inf : {J : Type} → Indices J K → (J → H) → H
  sup : {J : Type} → Indices J K → (J → H) → H
  glb : ∀ {J} (e : Indices J K) f x, base.le x (inf e f) ↔ ∀ j, base.le x (f j)
  lub : ∀ {J} (e : Indices J K) f x, base.le (sup e f) x ↔ ∀ j, base.le (f j) x

namespace IndexedAlgebra
/-- Indexed bounds on representatives descend to the same quotient
as the finitary operations, by their universal properties. -/
noncomputable def ofPreAlgebra (P : PreAlgebra A)
    (inf sup : {J : Type} → Indices J K → (J → A) → A)
    (glb : ∀ {J} (e : Indices J K) f x, P.le x (inf e f) ↔ ∀ j, P.le x (f j))
    (lub : ∀ {J} (e : Indices J K) f x, P.le (sup e f) x ↔ ∀ j, P.le (f j) x) :
    IndexedAlgebra K P.Carrier where
  base := P.algebra
  inf e := P.many (inf e)
  sup e := P.many (sup e)
  glb := by
    intro J e f a
    rw [← P.mk_rep a]
    change P.le (P.rep a) (inf e _) ↔ _
    rw [glb]; exact forall_congr' fun i => by rw [P.mk_rep]; exact (P.order_rep _ _).symm
  lub := by
    intro J e f a
    rw [← P.mk_rep a]
    change P.le (sup e _) (P.rep a) ↔ _
    rw [lub]; exact forall_congr' fun i => by rw [P.mk_rep]; exact (P.order_rep _ _).symm

inductive Expression (B : IndexedAlgebra K H) (I : Type) : ((I → H) → H) → Prop where
  | lit (a : H) : Expression B I (fun _ => a)
  | read (i : I) : Expression B I (fun s => s i)
  | bin (op : PositiveAlgebra.BinaryOp) : Expression B I f → Expression B I g →
      Expression B I (fun s => op.apply B.base (f s) (g s))
  | inf {J : Type} (e : Indices J K) (fs : J → (I → H) → H) : (∀ j, Expression B I (fs j)) →
      Expression B I (fun s => B.inf e (fun j => fs j s))
  | sup {J : Type} (e : Indices J K) (fs : J → (I → H) → H) : (∀ j, Expression B I (fs j)) →
      Expression B I (fun s => B.sup e (fun j => fs j s))

theorem Expression.neg {B : IndexedAlgebra K H} (h : Expression B I f) :
    Expression B I (fun s => B.base.neg (f s)) := .bin .arrow h (.lit _)
end IndexedAlgebra

end CK.Coefficients
