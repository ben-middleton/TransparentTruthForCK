import TransparentTruthForCK.TreeEquations

namespace CK.Coefficients

/-- For every infinite label set K the coefficient algebra has all bounds up to
its cardinality, involutive negation and simultaneous solutions with constants.
An embedding of the naturals is the explicit witness that K is infinite. -/
theorem coefficient_tables {K : Type} (infinite : Indices Nat K) :
    ∃ (H : Type) (B : IndexedAlgebra K H), B.base.one ≠ B.base.zero ∧
      (∀ x, B.base.neg (B.base.neg x) = x) ∧
      ∀ (I : Type) (f : I → (I → H) → H), (∀ i, IndexedAlgebra.Expression B I (f i)) →
        ∃ s, ∀ i, s i = f i s :=
  ⟨_,Tree.indexed infinite,Tree.nontrivial infinite,Tree.involutive infinite,fun _ => Tree.solve infinite⟩

end CK.Coefficients
