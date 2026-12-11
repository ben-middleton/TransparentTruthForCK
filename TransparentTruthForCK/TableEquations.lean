import TransparentTruthForCK.CoefficientAlgebra

namespace CK.Coefficients

/-- Only the two finitary scalar operations survive at a fixed pair of moves. -/
inductive ScalarExpression (V : Scalars S) (I : Type) : ((I → S) → S) → Prop where
  | lit (a : S) : ScalarExpression V I (fun _ => a)
  | read (i : I) : ScalarExpression V I (fun s => s i)
  | mul : ScalarExpression V I f → ScalarExpression V I g → ScalarExpression V I (fun s => V.mul (f s) (g s))
  | imp : ScalarExpression V I f → ScalarExpression V I g → ScalarExpression V I (fun s => V.imp (f s) (g s))

def ScalarSolvable (V : Scalars S) :=
  ∀ (I : Type) (sys : I → (I → S) → S),
    (∀ i, ScalarExpression V I (sys i)) → ∃ s, ∀ i, s i = sys i s

namespace Table
private theorem map_pair (f : A → B → C) {a b x y} (h : a = b) (k : x = y) : f a x = f b y := h ▸ k ▸ rfl
variable (V : Scalars S) (N : Indices Nat K) (E : Indices ResponseDomain.Move K)
abbrev Coord (I K : Type) := I × Move K × Move K
def assign (s : Coord I K → S) (i : I) := (presentation V N).embed (fun a x => s (i,a,x))
def Lifts (f : (I → (presentation V N).Carrier) → (presentation V N).Carrier) :=
  ∃ row : (Coord I K → S) → Table K S, (∀ a x, ScalarExpression V _ (fun s => row s a x)) ∧
    ∀ s, (presentation V N).embed (row s) = f (assign V N s)

theorem lift_infimum {F : J → (I → (presentation V N).Carrier) → (presentation V N).Carrier}
    (E' : Indices J K) {op : (J → (presentation V N).Carrier) → (presentation V N).Carrier}
    (commutes : ∀ f, op (fun i => (presentation V N).embed (f i)) = (presentation V N).embed (inf V E' f))
    (lifts : ∀ j, Lifts V N (F j)) : Lifts V N (fun s => op (fun j => F j s)) := by
  let row j := (lifts j).choose
  refine ⟨fun s => inf V E' (fun j => row j s),?_,?_⟩
  · intro a x
    cases h : E'.read x with
    | none => simp only [inf,h]; exact .lit _
    | some j => simp only [inf,h]; exact (lifts j).choose_spec.1 _ _
  · intro s; rw [← commutes]; exact congrArg op (funext fun j => (lifts j).choose_spec.2 s)

theorem lift_binary {I : Type} {f g : (I → (presentation V N).Carrier) → (presentation V N).Carrier}
    (op : PositiveAlgebra.BinaryOp) (ih : Lifts V N f) (ik : Lifts V N g) :
    Lifts V N (fun s => op.apply (presentation V N).algebra (f s) (g s)) := by
  let P := presentation V N
  obtain ⟨r,hr,vr⟩ := ih; obtain ⟨t,ht,vt⟩ := ik
  have eq (op' : Table K S → Table K S → Table K S)
      (h : ∀ a b, P.binary op' (P.embed a) (P.embed b) = P.embed (op' a b)) (s) :
      P.embed (op' (r s) (t s)) = P.binary op' (P.embed (r s)) (P.embed (t s)) := (h ..).symm
  cases op with
  | tensor =>
    refine ⟨fun s => tensor V (r s) (t s),fun a x => .mul (hr _ _) (ht _ _),fun s => ?_⟩
    exact (eq P.tensor P.binary_tensor s).trans (map_pair (P.binary P.tensor) (vr _) (vt _))
  | arrow =>
    refine ⟨fun s => arrow V (r s) (t s),fun a x => .imp (hr _ _) (ht _ _),fun s => ?_⟩
    exact (eq P.arrow P.binary_arrow s).trans (map_pair (P.binary P.arrow) (vr _) (vt _))
  | meet =>
    refine ⟨fun s => P.meet (r s) (t s),?_,fun s => (eq P.meet P.binary_meet s).trans
      (map_pair (P.binary P.meet) (vr _) (vt _))⟩
    intro a x; change ScalarExpression V _ (fun s => inf V N (ResponseDomain.either (r s) (t s)) a x)
    cases h : N.read x with
    | none => simp only [inf,h]; exact .lit _
    | some i =>
      cases i
      · exact (by simpa only [inf,h,ResponseDomain.either,if_pos rfl] using hr (Move.project (.column (N.key 0)) a) (Move.project .payload x))
      · next i => simpa only [inf,h,ResponseDomain.either,Nat.succ_ne_zero,if_false] using ht (Move.project (.column (N.key (i+1))) a) (Move.project .payload x)
  | join =>
    refine ⟨fun s => P.join (r s) (t s),?_,fun s => (eq P.join P.binary_join s).trans
      (map_pair (P.binary P.join) (vr _) (vt _))⟩
    intro a x; change ScalarExpression V _ (fun s => sup V N (ResponseDomain.either (r s) (t s)) a x)
    cases h : N.read a with
    | none => simp only [sup,h]; exact .lit _
    | some i =>
      cases i
      · simpa only [sup,h,ResponseDomain.either,if_pos rfl] using hr (Move.project .payload a) (Move.project (.column (N.key 0)) x)
      · next i => simpa only [sup,h,ResponseDomain.either,Nat.succ_ne_zero,if_false] using ht (Move.project .payload a) (Move.project (.column (N.key (i+1))) x)

theorem solve_lifted (h : ScalarSolvable V)
    (f : I → (I → (presentation V N).Carrier) → (presentation V N).Carrier)
    (lifted : ∀ i, Lifts V N (f i)) : ∃ s, ∀ i, s i = f i s := by
  let expanded (c : Coord I K) (s : Coord I K → S) := (lifted c.1).choose s c.2.1 c.2.2
  obtain ⟨s,sol⟩ := h _ expanded (fun c => (lifted c.1).choose_spec.1 _ _)
  refine ⟨assign V N s,fun i => ?_⟩
  have eq : (fun a x => s (i,a,x)) = (lifted i).choose s := funext fun a => funext fun x => sol (i,a,x)
  exact (congrArg (presentation V N).embed eq).trans ((lifted i).choose_spec.2 s)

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

theorem solvable_at_depths (h : ScalarSolvable V) (I : Type) (depths : I → Nat)
    (f : I → (I → (presentation V N).Carrier) → (presentation V N).Carrier)
    (formed : ∀ i, ResponseDomain.CoefficientExpression (presentation V N).algebra (moveInf V N E) I (depths i) (f i)) :
    ∃ s, ∀ i, s i = f i s :=
  indexed_solvable V N h f (fun i => (indexed V N).expression N E (formed i))

theorem solvable (h : ScalarSolvable V) :
    ResponseDomain.CoefficientSolvable (presentation V N).algebra (moveInf V N E) :=
  fun I d f formed => solvable_at_depths V N E h I (fun _ => d) f formed

end Table

theorem standardTruthModel_of_scalars (V : Scalars S) (nz : ¬ V.le V.one V.zero) (h : ScalarSolvable V) :
    Nonempty StandardTruthModel :=
  ResponseDomain.standardTruthModel_of_coefficients (Table.presentation V numberIndices).algebra
    (Table.moveInf V numberIndices moveIndices) (Table.separated V numberIndices nz)
    (Table.solvable V numberIndices moveIndices h)

end CK.Coefficients
