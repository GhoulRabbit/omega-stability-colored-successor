# Countable binary subshifts

[OrbitCriterion.lean](OrbitCriterion.lean) proves OrbitPeel.branching_criterion. For any closed shift-invariant X and strictly increasing N with p(N k + 2) ≤ p(N k + 1) + b at each k, X is countable if and only if neither the diagram of X nor that of its reversal admits a path with arbitrarily late diamonds. Here the function complexity X n counts words of length n + 1. A separate lemma bounded_levels gives the unbounded supply of good lengths from the lower linear assumption.

[OrbitDiamonds.lean](OrbitDiamonds.lean) proves the path criterion for arbitrary bounded-width diagrams with countably many parallel edges. [OrbitBlocks.lean](OrbitBlocks.lean) counts special factors. [OrbitTiles.lean](OrbitTiles.lean), [OrbitPaths.lean](OrbitPaths.lean) and [OrbitDecode.lean](OrbitDecode.lean) prove the correspondence via tile offsets. [OrbitMissing.lean](OrbitMissing.lean) controls the pasts omitted at a level. [OrbitReverse.lean](OrbitReverse.lean) combines the two directions.

[OrbitMain.lean](OrbitMain.lean) proves countable_iff_test, the independent finite-list certificate from the lower linear slope. The test is expressed solely in terms of cylinders and a predicate on finite partial words. This includes the marker count, the finite-orbit conclusion on the derivative, and the compactness argument reducing queries to finite cuts.

## Return maps

[Strict descent](SccStrict.lean) takes path assignments p, q, u on a common finite nonempty strongly connected graph. The two thin assignments p and q satisfy the path, nesting, absorption and capped idempotence hypotheses in [Graph.Pair](SccLedger.lean). The intervening u satisfies the stated endpoint, absorption, capped idempotence and double-return hypotheses. Then

    returns(q) + retained(f) < returns(p) + retained(g)

where f and g are the vertex maps for p and q. The return count counts edge labels present in their own paths. The retained count counts fixed vertices. With just p and q, Graph.monotone gives the weak inequality. [Graph.budget](SccBudget.lean) compares with the identity, and Graph.nonzero assumes two different edges at each source and preservation of the starting edge at fixed sources. The proof uses rational edge counts, vertex boundary maps and a cycle cut from an actual path in [SccCycle](SccCycle.lean).

[SccTransfer](SccTransfer.lean) handles lists of edges on two possibly different sets. Its lemmas transfer thinness and bound the return count and fixed vertex count after exchanging factors. Apply them in both directions for equality. [SccThreshold](SccThreshold.lean) treats a transitive factor relation, thin predecessors, a positive cost bounded by b and the strict loss between thin terms separated by a thick term. It proves the bound of 2b−1 on alternations, the parity rule, monotonicity and the late-interval criterion given a homogeneous subsequence and interval nesting.

## Fixed word counts

[SparsePath](SparsePath.lean) starts from a schedule of binary prefixes ordered by length, with distinct prefixes at a common length, witnesses for both children and coverage of all first divergences. The right-branch records preserve injectivity and have exactly k+1 restrictions on any k sites. [SparseScore](SparseScore.lean) proves increment bounds on the displayed integer sum for k active gaps, as well as invariance under adding inactive terms.

The reduction to common components, Ramsey extraction, hierarchy classification, upper-slope and height constructions, window geometry and model theory are in the paper. The report below covers the stated Lean results.

## Reproduction

The toolchain is Lean 4.19.0. The Lake configuration pins mathlib to the commit for v4.19.0. From this directory, with Lean installed through elan and Python 3.10 or later, run

```sh
lake update
lake exe cache get
lake build
lake env python verify.py
```

The final command rebuilds every local module in a fresh object directory with warnings as errors, records SHA-256 hashes and checks the axioms reported for 224 declarations. The [record](verification.txt) allows only propositional extensionality, classical choice and quotient soundness. Neither a prebuilt project object nor an additional mathematical axiom is needed.
