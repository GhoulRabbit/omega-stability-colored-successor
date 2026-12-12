# Countable binary subshifts

[OrbitCriterion.lean](OrbitCriterion.lean) proves OrbitPeel.branching_criterion. For any closed shift-invariant X and strictly increasing N with p(N k + 2) ≤ p(N k + 1) + b at each k, X is countable if and only if neither the diagram of X nor that of its reversal admits a path with arbitrarily late diamonds. Here the function complexity X n counts words of length n + 1. A separate lemma bounded_levels gives the unbounded supply of good lengths from the lower linear assumption.

[OrbitDiamonds.lean](OrbitDiamonds.lean) proves the path criterion for arbitrary bounded-width diagrams with countably many parallel edges. [OrbitBlocks.lean](OrbitBlocks.lean) counts special factors. [OrbitTiles.lean](OrbitTiles.lean), [OrbitPaths.lean](OrbitPaths.lean) and [OrbitDecode.lean](OrbitDecode.lean) prove the correspondence via tile offsets. [OrbitMissing.lean](OrbitMissing.lean) controls the pasts omitted at a level. [OrbitReverse.lean](OrbitReverse.lean) combines the two directions.

[OrbitMain.lean](OrbitMain.lean) proves countable_iff_test, the independent finite-list certificate from the lower linear slope. The test is expressed solely in terms of cylinders and a predicate on finite partial words. This includes the marker count, the finite-orbit conclusion on the derivative, and the compactness argument reducing queries to finite cuts.

Vertex labels use a classical injection into the natural numbers. The Lean theorems are mathematical equivalences. They do not formalize the choice of an effective labeling, Büchi determinization, the upper and lower complexity classifications, the sparse and periodic constructions, or the model-theoretic applications.

## Reproduction

The toolchain is Lean 4.19.0. The Lake configuration pins mathlib to the commit for v4.19.0. From this directory, with Lean installed through elan and Python 3.10 or later, run

```sh
lake update
lake exe cache get
lake build
lake env python verify.py
```

The final command rebuilds every local module in a fresh object directory with warnings as errors, records SHA-256 hashes and checks the axioms reported for 129 declarations. The [record](verification.txt) allows only propositional extensionality, classical choice and quotient soundness. Neither a prebuilt project object nor an additional mathematical axiom is needed.

