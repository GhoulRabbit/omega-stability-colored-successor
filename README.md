# A word-complexity threshold for omega-stability in colored successor structures

Zirun Nie · Qiuzhen College, Tsinghua University · Version 2 · 2026-12-12 · [Version 1, 2026-12-06](https://github.com/GhoulRabbit/omega-stability-colored-successor/tree/1bc0ffc924a344aef888fc507a4be99bcb89e452)

[Paper page](https://ghoulrabbit.github.io/omega-stability-colored-successor/) · [Full text (PDF)](paper.pdf) · [TeX source](paper.tex) · [Lean proofs](lean/) · [Verification record](lean/verification.txt)

## How many right special words suffice to make countability of a decidable subshift hard? When is a colored successor theory omega-stable?

Let X be a binary subshift with decidable language. Its complete free successor theory with all permitted words infinitely realized is ω-stable exactly when X is countable. Write d(n) = p(n+1) − p(n). For finite liminf d(n), or finite lower linear slope, the sharp uniform oracle is the second jump. Across uniformly decidable families the possible index sets are exactly Δ⁰₃, and under a common bound they are exactly the finite Boolean combinations of Π⁰₂ sets. For any computable nondecreasing unbounded h the problem becomes Π¹₁-complete on a family with d(n) tending to infinity but eventually bounded by h(n), with uniformly decidable prime presentations on one permutation. The bounded case uses two diagrams of right special words, built in opposite directions.

[Donoso, Durand, Maass and Petite, Theorem 5.5](https://arxiv.org/abs/2003.06328v2) · [Pavlov and Vanier, Lemma 3.3](https://doi.org/10.3934/dcds.2020334) · [Piterman, Theorem 3.10](https://arxiv.org/abs/0705.2205v2)

## 如何从词复杂度判断一个二元子移位是否可数？带一个颜色的后继结构何时 ω 稳定？

允许的每个词均出现无穷多次时，ω 稳定性等价于颜色空间可数。令 p(n) 为长度 n 的词数，d(n) 为其一阶差分。若 d(n) 或 p(n)/n 的下极限有限，第二次图灵跳跃就足够，且这个界最优。所有一致可判定族的指标集恰为 Δ⁰₃。若各成员的下极限有公共上界，恰好得到 Π⁰₂ 集的有限布尔组合。若 d(n) 趋于无穷，即便要求它最终低于任给的可计算非减无界正整数函数，判定问题也可达 Π¹₁ 完备。

## Formal verification

Lean verifies the two-diagram countability theorem from the first-difference bound and a separate finite certificate from the lower linear bound. The automata and computability arguments, model theory, and constructions proving sharpness are in the paper.

Lean 4.19.0 rebuilt all 21 modules in an empty object directory. The verification record reports the axiom dependencies of 129 declarations. [Main file](lean/OrbitCriterion.lean) · [Scope and reproduction](lean/README.md)

## Citation

Zirun Nie. A word-complexity threshold for omega-stability in colored successor structures. Preprint, version 2, 2026-12-12. https://ghoulrabbit.github.io/omega-stability-colored-successor/ [Citation file](CITATION.cff) · [First version](https://github.com/GhoulRabbit/omega-stability-colored-successor/tree/1bc0ffc924a344aef888fc507a4be99bcb89e452).
