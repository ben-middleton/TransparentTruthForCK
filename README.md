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

A sentence may refer to itself, even in the antecedent of a conditional. [`standardTruthModel`](TransparentTruthForCK/StandardModel.lean) handles these cycles by solving all the truth equations at once. The first two steps give a [purely algebraic lemma](TransparentTruthForCK/CoefficientTheorem.lean) that can be checked independently with `lake build TransparentTruthForCK.CoefficientTheorem`.

1. **Unfold the equations.** Represent each coefficient by a possibly infinite formula tree. Replace each equation $X_i = F_i(X)$ by $X_i = 1 \otimes F_i(X)$. Multiplying by the unit adds a root to the tree and leaves its value unchanged. After $n$ rounds of substitution the first $n$ levels have stabilized. The stable labels give a simultaneous solution. [Tree operations](TransparentTruthForCK/TreeAlgebra.lean) · [Equation solver](TransparentTruthForCK/TreeEquations.lean)
2. **Compare trees by proofs.** An auxiliary affine calculus orders the trees. Its proofs are well-founded even when the formulas are infinite. Induction on the proofs makes cut admissible, so comparisons compose. The empty sequent is underivable, keeping zero and one distinct. The resulting theorem, `Coefficients.coefficient_tables`, allows bounds indexed by any set that embeds in the chosen infinite label set. [Algebraic definitions](TransparentTruthForCK/Algebra.lean) · [Induction](TransparentTruthForCK/ProofBudget.lean) · [Cut](TransparentTruthForCK/AffineTrees.lean)
3. **Obtain numeral witnesses.** A family assigns a coefficient to each input. An input witnessing a join must name a summand and supply its witness. Responses can inspect countably many tags, which gives both distributive laws. Each family equation expands into coefficient equations, one per input. [Response maps](TransparentTruthForCK/ResponseMaps.lean) · [Family algebra](TransparentTruthForCK/FamilyAlgebra.lean) · [Family equations](TransparentTruthForCK/FamilyEquations.lean)
4. **Interpret CK.** `PositiveAlgebra.sentence_solution` uses two coordinates per formula and numerical assignment. Swapping them interprets negation. One extra meet forces their product to be zero and then drops out, leaving the original equations. The whole system has depth two. [Equations](TransparentTruthForCK/Equations.lean) · [Orthogonal pairs](TransparentTruthForCK/TwistRepresentation.lean) · [Transparent sentence values](TransparentTruthForCK/TransparentValues.lean)
5. **Pass to worlds.** The prime-filter representation turns the values into extensions. To retain countably many worlds, close the root under star, witnesses to failed implications, and reassociation of edges. The witnesses at the root meet every nonempty basic open set, so both quantifier clauses survive the restriction. [Prime filters](TransparentTruthForCK/PrimeFrame.lean) · [Quantifier representation](TransparentTruthForCK/Representation.lean) · [Truth lemma](TransparentTruthForCK/SentenceValues.lean) · [Countable worlds](TransparentTruthForCK/CountableWorlds.lean)
6. **Verify uniform disquotation.** For each fixed formula A, `Coding.substitutionTerm A` is a term of arithmetic that computes the code of A with its free variables replaced by numerals. The coding stores a term's leading successors separately, which makes this calculation possible with addition and multiplication. `uniformDisquotation_valid` proves that the universally closed biconditional holds at the root of every transparent model with standard arithmetic. [Gödel coding](TransparentTruthForCK/Coding.lean) · [Uniform disquotation](TransparentTruthForCK/Uniform.lean)

`PA_T` adds sentential disquotation to PA. PA allows substitution of equals throughout the truth language and restricts induction to arithmetic formulas. `PA_T_arithmetic_sound` proves that every arithmetic consequence of `PA_T` is true in ℕ. After adding all true arithmetic sentences, `PA_T_with_TA_exact` gives the converse as well. `WithUniformTA` includes both true arithmetic and uniform disquotation, and `CK.arithmetic_exact` gives the same equivalence for that theory. `CK.omega_consistency` and `CK.omega_consistency_all` give the existential and universal forms of ω-consistency for `WithUniformTA`, even for formulas containing truth. Both forms also hold for `PA_T`. [Arithmetic theories](TransparentTruthForCK/Theory.lean) · [Corollaries](TransparentTruthForCK/StandardModel.lean)

The library also exports the independent [dyadic scalar solution](TransparentTruthForCK/GridEquations.lean) and [table construction](TransparentTruthForCK/TableEquations.lean). To build just the standard model and its dependencies, run `lake build TransparentTruthForCK.StandardModel`.

## The pointwise counterexample

In a pointwise model, an existential sentence holds at a world exactly when it has a witness there. In a neighborhood model, it suffices that every neighborhood of that world contains a world with a witness. The appendix gives a sentence K that holds at the least world of every pointwise model even though CK cannot prove it. Some neighborhood model refutes K at its least world, so restricting the semantics to pointwise models loses completeness. [Paper appendix](tex/TransparentTruthForCK.tex#L976) · [Lean theorem](TransparentTruthForCK/PointwiseRefutation.lean)
