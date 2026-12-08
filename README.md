# Transparent Truth for CK

A Lean 4 formalization of *Transparent Truth for CK*. The main theorem, `CK.standardTruthModel : Nonempty CK.StandardTruthModel`, proves the existence of a neighborhood model with standard arithmetic on `Nat` and at most countably many worlds. Every sentence agrees with its truth ascription at every world, and every uniform disquotation axiom holds. At the least world, each true existential has a true numeral instance and each failed universal has a failed numeral instance. The theorem has no hypotheses. [Paper (PDF)](tex/TransparentTruthForCK.pdf) · [LaTeX source](tex/TransparentTruthForCK.tex)

## Build

Use Lean 4.19.0 and run the following command in this directory. The package uses Lean's standard library and has no external package dependencies.

```sh
lake build
```

Import the library with `import TransparentTruthForCK`. The declarations are in the `CK` namespace. Lean reports the foundational dependencies of a theorem with `#print axioms`, as follows.

```lean
import TransparentTruthForCK
#print axioms CK.standardTruthModel
#print axioms CK.neighborhood_completeness
#print axioms CK.PointwiseConditional.pointwise_gap
```

For each of these three theorems, Lean reports `propext`, `Classical.choice`, and `Quot.sound`.

## CK consequence

`Entails Γ A` is the paper's external consequence relation. A proof uses a finite list of premises from Γ. The list may repeat or omit members. `Deriv Δ A` records the individual occurrences available for discharge. Exchange, weakening and cut are primitive. The proofs use the calculus with cut directly.

| Lean declaration | What it proves |
| --- | --- |
| `Deriv.cutViaImp` | Implication introduction and modus ponens implement an application of cut, including on a quantified formula. |
| `Entails.local_deduction` | Adding a reusable premise A yields B exactly when some finite fusion power of A implies B from the original premises. |
| `Model.sound` and `Model.entails_sound` | Every occurrence-sensitive derivation preserves its product inequality. External consequence preserves truth at the least world. |
| `Entails.external_duplication` | Every formula entails its fusion with itself. |
| `neighborhood_completeness` | For any premise set and any open formula, external consequence is equivalent to truth preservation at the root of every neighborhood model under every assignment. |
| `PropFormula.completeness` | Propositional external consequence is truth preservation at the least world of every reduced CK frame under arbitrary upset valuations. |
| `Entails.curry_two` and `CurrySentence.single_use_underivable` | If Γ proves C ↔ (C → B), then Γ proves C² → B, where C² is the second fusion power. For the explicit diagonal sentence C with B = ⊥, PA with sentential disquotation cannot prove C → ⊥. |
| `PointwiseConditional.pointwise_gap` | The appendix’s sentence K holds at the root of every pointwise model and is underivable in CK. |
| `PropFormula.algebra_completeness` | External propositional consequence is preservation of the unit in every CK algebra. |
| `classical_fragment` and `classical_identity` | Predicate decision axioms recover classical consequence in the selected sublanguage. The identity version also assumes the equality axioms and takes a quotient of the individual domain by the equality congruence. |
| `PA.classical_consequences` | An arithmetic sentence follows from PA in external CK exactly when it holds in every classical model of PA with logical identity. |

The language has the arithmetic function symbols, equality, truth and additional predicate symbols of arbitrary finite arity. Finite variable types and de Bruijn indices enforce scope and freshness. The neighborhood clauses interpret a universal as the interior of the intersection of its instances, and an existential as the closure of their union. Admissibility of formula extensions follows by induction from the atomic interpretations and the closure conditions on admissible families. [Syntax](TransparentTruthForCK/Syntax.lean) · [Calculus](TransparentTruthForCK/Calculus.lean) · [Neighborhood semantics](TransparentTruthForCK/Neighborhood.lean) · [Soundness](TransparentTruthForCK/Soundness.lean)

The completeness proof constructs a prime theory omitting the conclusion of any underivable consequence. Each omitted universal has a parameter instance outside the theory. Term formation gives the individual domain. Prime filters of the Lindenbaum algebra give the worlds, and the canonical truth lemma applies to every assignment. [Prime theory](TransparentTruthForCK/HenkinTheory.lean) · [Lindenbaum algebra](TransparentTruthForCK/Lindenbaum.lean) · [Quantifier bounds](TransparentTruthForCK/QuantifierBounds.lean) · [First-order completeness](TransparentTruthForCK/Completeness.lean) · [Propositional completeness](TransparentTruthForCK/Propositional.lean)

## The unrestricted truth model

The construction starts with the Łukasiewicz interval represented by dyadic approximations. The scalar equations use constants, variables, product and residual. A finite cubical parity argument supplies approximate solutions on arbitrarily fine grids. A fine filter makes the finite observations consistent across all equations and precisions, yielding exact simultaneous scalar solutions. [Cubical argument](TransparentTruthForCK/CubicalGrid.lean) · [Interval](TransparentTruthForCK/IntervalScalars.lean) · [Grid equations](TransparentTruthForCK/GridEquations.lean) · [Unconditional theorem](TransparentTruthForCK/StandardModel.lean)

`Coefficients.coefficient_tables` supplies a nontrivial involutive coefficient algebra for every infinite label set. It has meets and joins indexed by any set that embeds in the label set. It solves simultaneous equations built from constants, variables, lattice operations, product, residual and those indexed bounds. [Coefficient lemma](TransparentTruthForCK/CoefficientTheorem.lean)

The paper uses tables with monotone scores and continuous maps between moves. In Lean a coefficient table is any scalar-valued function of two moves. The maps witnessing a comparison are monotone, and their composition uses a least fixed point for the intermediate move. Families of table values then give the countably join-prime unit used to extract numeral witnesses. Their response maps can branch after countably many observations. The implementation represents programs by compatible sets of rules with countably many tests. [Table comparisons](TransparentTruthForCK/TableOrder.lean) · [Coefficient equations](TransparentTruthForCK/TableEquations.lean) · [Response maps](TransparentTruthForCK/ResponseMaps.lean) · [Family equations](TransparentTruthForCK/FamilyEquations.lean)

1. `PositiveAlgebra.sentence_solution` reduces evaluation of the full language to a positive system of depth three. An extra meet enforces orthogonality of the two coordinates. The proof shows that this correction preserves the original equations, including cyclic references through conditional antecedents. `transparent_sentence_values` packages the resulting algebra of orthogonal pairs of family values and a table indexed by formulas with numerical assignments. [Equations](TransparentTruthForCK/Equations.lean) · [Transparent sentence values](TransparentTruthForCK/TransparentValues.lean)
2. `ResiduatedLattice.PrimeFilter.representation` builds the reduced CK frame and proves the ternary clause for implication. The construction includes prime-filter separation and the intermediate worlds needed for reassociation. The topology generated by represented values and their complements gives the two neighborhood quantifier clauses. [Prime-filter separation](TransparentTruthForCK/PrimeFilter.lean) · [Frame construction](TransparentTruthForCK/PrimeFrame.lean) · [Quantifier representation](TransparentTruthForCK/Representation.lean)
3. The truth lemma identifies evaluation at every world with the represented value of the formula at its assignment. The join-prime unit supplies a numeral witness for each existential true at the root. The countable restriction uses a topology generated by the retained sentence extensions and their complements. It preserves every formula at every retained world and assignment. [Sentence values](TransparentTruthForCK/SentenceValues.lean) · [Orthogonal twist](TransparentTruthForCK/TwistRepresentation.lean) · [Countable worlds](TransparentTruthForCK/CountableWorlds.lean)
4. For each fixed formula A, `Coding.substitutionTerm A` is a term of arithmetic that computes the code of A with its free variables replaced by numerals. The coding stores a term's leading successors separately, which makes this calculation possible with addition and multiplication. `uniformDisquotation_valid` proves that the universally closed biconditional holds at the root of every transparent model with standard arithmetic. [Gödel coding](TransparentTruthForCK/Coding.lean) · [Uniform disquotation](TransparentTruthForCK/Uniform.lean)

`PA_T` adds sentential disquotation to PA. PA allows substitution of equals throughout the truth language and restricts induction to arithmetic formulas. `PA_T_arithmetic_sound` proves that every arithmetic consequence of `PA_T` is true in ℕ. After adding all true arithmetic sentences, `PA_T_with_TA_exact` gives the converse as well. `WithUniformTA` includes both true arithmetic and uniform disquotation, and `CK.arithmetic_exact` gives the same equivalence for that theory. `CK.omega_consistency` and `CK.omega_consistency_all` give the existential and universal forms of ω-consistency for `WithUniformTA`, even for formulas containing truth. Both forms also hold for `PA_T`. [Arithmetic theories](TransparentTruthForCK/Theory.lean) · [Corollaries](TransparentTruthForCK/StandardModel.lean)

## The pointwise counterexample

The countermodel interprets the predicates of K using regular opens of Cantor space and the paper’s eight-coordinate multiplication table. The appendix supplies involutive negation by an ordinal sum. Lean uses the orthogonal twist and compares the positive coordinates of the antecedent and consequent. In the first component at grade `ab`, the antecedent covers Cantor space and the consequent is empty. Algebraic soundness therefore excludes a CK proof of K. [Cantor algebra](TransparentTruthForCK/CantorAlgebra.lean) · [Valuation](TransparentTruthForCK/CounterValuation.lean) · [Refutation and pointwise gap](TransparentTruthForCK/PointwiseRefutation.lean)
