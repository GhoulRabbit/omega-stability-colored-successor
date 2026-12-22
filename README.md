# A word-complexity threshold for omega-stability in colored successor structures

Zirun Nie · Qiuzhen College, Tsinghua University · Version 3.0 · 21 December 2026

[Paper page](https://ghoulrabbit.github.io/omega-stability-colored-successor/) · [Paper (PDF)](paper.pdf) · [TeX source](paper.tex) · [Citation file](CITATION.cff) · [All preprints](https://ghoulrabbit.github.io/)

## Countability of subshifts

How hard is it to decide whether a subshift is countable?

Let p(n) count the allowed words of length n and set d(n) = p(n+1) − p(n). In a uniformly decidable family with liminf d(n) ≤ b, for a fixed positive integer b, the possible uncountability index sets are precisely the (2b−1)st difference class over Π⁰₂. Use nested recurrence tests and accept when the largest successful index is odd. Countability has the complementary class. The same thresholds apply with p(n)/n in place of d(n), and examples already attain them with upper slope exactly b.

## Omega-stability of colored successor theories

When is a colored successor theory omega-stable?

For a free permutation with a unary color, forbid precisely the missing words and require infinitely many occurrences of each allowed word. The resulting complete theory is ω-stable exactly when the two-sided color space is countable. Without a common bound, finiteness of the lower limit gives exactly the Δ⁰₃ index sets.

## Word complexity and cardinality

Can two subshifts have the same complexity function and different cardinalities?

Yes. For any computable nondecreasing unbounded positive h one can fix the entire function p, with d(n) tending to infinity and eventually at most h(n), and still obtain Π¹₁-complete countability. Every theory in the constructed family has a uniformly decidable prime presentation on one fixed permutation.

## Cantor–Bendixson height and Morley rank

How large can the Cantor–Bendixson height or Morley rank be?

For a countable subshift the sharp height under either lower limit bound b is b+2. Under an upper slope bound c in [b, b+1), the maximum is b+1 below b+1/2 and b+2 from b+1/2 on. At the transition the larger height requires unbounded excess over cn. The Morley degree at the maximum can be prescribed.

[U. Andrews on computable model theory](https://conferences.leeds.ac.uk/lc2016/wp-content/uploads/sites/4/2017/01/s-Andrews-2.pdf#page=27) · [Pavlov and Vanier on complexity and Turing spectra](https://arxiv.org/abs/1903.04325) · [Ormes and Pavlov on nonuniform recurrence](https://arxiv.org/abs/1907.06626)

## 着色后继结构理论的 ω-稳定性

怎样判断着色后继结构的理论是否 ω-稳定？

设自由置换的每个位置只有黑白两色，允许的有限色串都出现无限多次。数一数长度为 n、右边既能接黑又能接白的串。如果这个数的下极限至多为正整数 b，那么判定双向色列空间不可数，恰好需要 Π⁰₂ 差分层级中的第 2b−1 层。判定 ω-稳定性取其补类。只要求下极限有限而不给共同界时，可能的指标集恰好是 Δ⁰₃。

## 子移位的词复杂度与可数性

词复杂度完全相同，子移位的可数性也会相同吗？

把每个长度的词数全部固定，仍可让可数性判定达到 Π¹₁ 完全。例子里相邻两项的差趋于无穷，却能慢过任意预先指定的无界可计算非减函数。对可数情形，文中还给出了 Cantor–Bendixson 高度与 Morley 秩关于增长斜率的精确界。

## Main results

- [Page 2 — Exact difference classes](paper.pdf#page=2)
- [Page 3 — A single complexity function](paper.pdf#page=3)
- [Page 4 — Definable sets and Morley rank](paper.pdf#page=4)
- [Page 6 — Nonrecurrent orbits and special words](paper.pdf#page=6)
- [Page 8 — The extra half unit of slope](paper.pdf#page=8)
- [Page 9 — Examples with prescribed height and degree](paper.pdf#page=9)
- [Page 12 — Return paths](paper.pdf#page=12)
- [Page 14 — The dimension lost at a double return](paper.pdf#page=14)
- [Page 16 — A two-vertex calculation](paper.pdf#page=16)
- [Page 17 — The nested tests](paper.pdf#page=17)
- [Page 18 — Mechanical words and sharpness](paper.pdf#page=18)
- [Page 22 — Fixing the word counts](paper.pdf#page=22)
- [Page 24 — Counting across a gap](paper.pdf#page=24)
- [Page 25 — Uniform prime embeddings](paper.pdf#page=25)
- [Page 26 — Continuous reductions and alternative criteria](paper.pdf#page=26)
- [Page 29 — Scope of verification](paper.pdf#page=29)

## Proofs and reproduction

Lean 4.19.0 checked 41 modules with axiom reports for 224 declarations. These include two countability criteria, strict descent on a common strongly connected graph, the exchange of factors, the bound on alternations from the descent hypotheses, split projections and the estimate for the first difference of the stated sum. The model theory, construction of the diagrams for the sharp bound, hierarchy arguments and geometric word count are proved in the paper.

[Lean guide](lean/README.md) · [Two diagrams](lean/OrbitCriterion.lean) · [Strict descent](lean/SccStrict.lean) · [Exchange of factors](lean/SccTransfer.lean) · [Nested tests](lean/SccThreshold.lean) · [Tree coding](lean/SparsePath.lean) · [Axiom report](lean/verification.txt)

The three programs test capped path maps on ten graphs, all five-step schedules of binary splits and rotation languages along 1,728 finite streams. The last printed line of each program gives the counts in the linked JSON record. The root-level verify.py and verification.txt preserve the separate tests of the version 2 construction.

Compile the paper with XeLaTeX, Times New Roman and TeX Gyre Termes Math. Run the scripts at the repository root with Python 3.10 or later.

```sh
python -B checks/returns.py
python -B checks/skeleton.py
python -B checks/rotations.py
```

[Return paths](checks/returns.py) · [Graph record](checks/returns.json) · [Word counts](checks/skeleton.py) · [Word record](checks/skeleton.json) · [Rotations](checks/rotations.py) · [Rotation record](checks/rotations.json)

I proposed the model-theoretic direction and requested sharper results. Astra, an AI assistant from OpenAI, developed the proofs, checked the literature, wrote the paper and prepared and ran the formal and finite checks. This is a preprint.

PDF SHA-256 `b9113eded7813ec9b0d4ecfdbd35db939aeb5441480f8014921379606e6fd9bc`

## Citation and versions

Zirun Nie. A word-complexity threshold for omega-stability in colored successor structures. Preprint, version 3.0, 21 December 2026. https://github.com/GhoulRabbit/omega-stability-colored-successor/tree/v3.0

- [v3.0, 21 December 2026](https://github.com/GhoulRabbit/omega-stability-colored-successor/tree/v3.0) determines the exact difference classes and height thresholds and gives hardness at fixed word counts.
- [Typeset v2, 18 December 2026](https://github.com/GhoulRabbit/omega-stability-colored-successor/tree/5cd64accf5629333f1995bd842e966e1bb032d80) preserves the second edition in the common layout.
- [v2.0, 12 December 2026](https://github.com/GhoulRabbit/omega-stability-colored-successor/tree/94f877e55328281c31b71e2a09a6061bc216797e) includes two decision criteria and their Lean proofs.
- [v1.0, 6 December 2026](https://github.com/GhoulRabbit/omega-stability-colored-successor/tree/1bc0ffc924a344aef888fc507a4be99bcb89e452) is the first public version.

```bibtex
@misc{Nie2026ColoredSuccessor,
  author = {Nie, Zirun},
  title = {A word-complexity threshold for omega-stability in colored successor structures},
  year = {2026},
  note = {Preprint, version 3.0, 21 December 2026},
  url = {https://github.com/GhoulRabbit/omega-stability-colored-successor/tree/v3.0}
}
```
