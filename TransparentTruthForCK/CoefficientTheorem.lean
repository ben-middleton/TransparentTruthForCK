import TransparentTruthForCK.StandardModel

namespace CK.Coefficients

/-- Indexed bounds are supplied for every index set that embeds in K. -/
structure IndexedAlgebra (K H : Type) where
  base : PositiveAlgebra H
  inf : {J : Type} → Indices J K → (J → H) → H
  sup : {J : Type} → Indices J K → (J → H) → H
  glb : ∀ {J} (e : Indices J K) f x, base.le x (inf e f) ↔ ∀ j, base.le x (f j)
  lub : ∀ {J} (e : Indices J K) f x, base.le (sup e f) x ↔ ∀ j, base.le (f j) x

namespace IndexedAlgebra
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

namespace Table
variable (V : Scalars S) (N : Indices Nat K)
noncomputable def indexed : IndexedAlgebra K (presentation V N).Carrier where
  base := (presentation V N).algebra
  inf e := (presentation V N).many (inf V e)
  sup e := (presentation V N).many (sup V e)
  glb := by
    intro J E f a
    let P := presentation V N
    rw [← P.mk_rep a]
    change Below V (P.rep a) (inf V E _) ↔ _
    rw [inf_glb]; exact forall_congr' fun i => by rw [P.mk_rep]; exact (P.order_rep _ _).symm
  lub := by
    intro J E f a
    let P := presentation V N
    rw [← P.mk_rep a]
    change Below V (sup V E _) (P.rep a) ↔ _
    rw [sup_lub]; exact forall_congr' fun i => by rw [P.mk_rep]; exact (P.order_rep _ _).symm

theorem indexed_solvable (h : ScalarSolvable V) (f : I → (I → (presentation V N).Carrier) → (presentation V N).Carrier)
    (formed : ∀ i, IndexedAlgebra.Expression (indexed V N) I (f i)) : ∃ s, ∀ i, s i = f i s := by
  apply solve_lifted V N h
  intro i
  let P := presentation V N
  have lift {g} (form : IndexedAlgebra.Expression (indexed V N) I g) : Lifts V N g := by
    induction form with
    | lit x => exact ⟨fun _ => P.rep x,fun _ _ => .lit _,fun _ => P.mk_rep x⟩
    | read i => exact ⟨fun s a x => s (i,a,x),fun a x => .read (i,a,x),fun _ => rfl⟩
    | bin op _ _ l r => exact lift_binary V N op l r
    | inf e fs _ ih =>
      apply lift_infimum V N e _ ih
      exact P.many_mk _ (fun {p q} pq => (inf_glb V e q _).mpr fun j => trans V (projection_inf V e p j) (pq j))
    | sup e fs _ ih =>
      let row j := (ih j).choose
      refine ⟨fun s => sup V e (fun j => row j s),?_,?_⟩
      · intro a x
        cases eq : e.read a with
        | none => simp only [sup,eq]; exact .lit _
        | some j => simp only [sup,eq]; exact (ih j).choose_spec.1 _ _
      · intro s
        have commutes := P.many_mk (sup V e) (fun {p q} pq =>
          (sup_lub V e p _).mpr fun j => trans V (pq j) (injection V e q j)) (fun j => row j s)
        exact commutes.symm.trans (congrArg ((indexed V N).sup e) (funext fun j => (ih j).choose_spec.2 s))
  exact lift (formed i)

private def flip (a : Table K S) : Table K S := fun x y => V.imp (a y x) V.zero

theorem negate_embed (a : Table K S) :
    (presentation V N).algebra.neg ((presentation V N).embed a) = (presentation V N).embed (flip V a) := by
  let P := presentation V N
  change P.binary P.arrow (P.embed a) (P.embed P.zero) = _
  rw [P.binary_arrow]
  apply P.mk_eq.mpr
  constructor
  · refine ⟨⟨fun _ y => Move.pair y Move.empty,fun x _ => Move.project .left x,
      Move.combine Move.pair_mono Move.second_mono (Move.const_mono _),Move.projection _ Move.first_mono,?_⟩⟩
    intro a y; simp only [presentation,arrow,flip,Move.left_pair]; exact V.refl _
  · refine ⟨⟨fun _ y => Move.project .left y,fun x _ => Move.pair x Move.empty,
      Move.projection _ Move.second_mono,Move.combine Move.pair_mono Move.first_mono (Move.const_mono _),?_⟩⟩
    intro a y; simp only [presentation,arrow,flip,Move.left_pair]; exact V.refl _

theorem negate_involutive (invol : ∀ x, V.imp (V.imp x V.zero) V.zero = x) :
    ∀ a, (presentation V N).algebra.neg ((presentation V N).algebra.neg a) = a := by
  rintro ⟨a⟩
  let P := presentation V N
  change P.algebra.neg (P.algebra.neg (P.embed a)) = P.embed a
  rw [negate_embed,negate_embed]
  exact congrArg P.embed (funext fun x => funext fun y => invol (a x y))

end Table

/-- For every infinite label set K the coefficient algebra has all bounds up to
its cardinality, involutive negation and simultaneous solutions with constants.
An embedding of the naturals is the explicit witness that K is infinite. -/
theorem coefficient_tables {K : Type} (infinite : Indices Nat K) :
    ∃ (H : Type) (B : IndexedAlgebra K H), B.base.one ≠ B.base.zero ∧
      (∀ x, B.base.neg (B.base.neg x) = x) ∧
      ∀ (I : Type) (f : I → (I → H) → H), (∀ i, IndexedAlgebra.Expression B I (f i)) →
        ∃ s, ∀ i, s i = f i s :=
  ⟨_,Table.indexed Dyadic.scalars infinite,Table.separated _ infinite Dyadic.nontrivial,
    Table.negate_involutive _ infinite Dyadic.neg_involutive,fun _ => Table.indexed_solvable _ infinite Dyadic.scalar_solvable⟩

end CK.Coefficients
