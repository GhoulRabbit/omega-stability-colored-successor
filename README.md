# A word-complexity threshold for omega-stability in colored successor structures

Zirun Nie · Qiuzhen College, Tsinghua University · 6 December 2026 · Version 1.0

[Paper (PDF)](paper.pdf) · [Paper page](https://ghoulrabbit.github.io/omega-stability-colored-successor/) · [TeX source](paper.tex)

## Can we decide whether a theory is omega-stable from the allowed finite words of a binary colored successor?

For the complete colored-successor theory with a decidable word language and infinitely many occurrences of each allowed word, a finite lower linear slope for word counts gives a decision procedure relative to the join of the finite Turing jumps. For every computable nondecreasing unbounded h, a uniformly decidable family with word counts O(n h(n)) already has a Π¹₁-complete omega-stability index set. The family has uniformly decidable prime models on one fixed permutation.

This paper poses the word-growth restriction. Andrews records the unrestricted completeness result. Peretyat'kin relates omega-stability to tree superatomicity in rich signatures. The linear-side argument uses the nonrecurrent-orbit bound of Pavlov and Vanier, Lemma 3.3. [Andrews, Computable Model Theory, slide 27](https://conferences.leeds.ac.uk/lc2016/wp-content/uploads/sites/4/2017/01/s-Andrews-2.pdf#page=27) · [Peretyat'kin, Theorem 4.3](https://doi.org/10.33048/semi.2024.21.021) · [Pavlov and Vanier, Lemma 3.3 and Theorem 4.7](https://doi.org/10.3934/dcds.2020334).

## 怎样判断一个理论是否 ω-稳定？只知道允许的有限黑白图案，能判断元素的完整类型是否可数吗？

在每个允许词出现无穷多次的理论中，若某个固定常数 C 使得无穷多个长度 n 的图案数都至多为 Cn，则全部有限次图灵跳跃的有效直和足以判定 ω-稳定性。允许上界再乘一个任意缓慢增长的无界可计算因子，即可得到与判断可计算树是否有无穷分支同级的困难性。困难实例共享同一个底层置换。

## Verification

Python 3, standard library. Four test trees cover 39,364 prefixes, 10,636 sparse words, 65,528 binary decisions and 8,276 color checks under embeddings, along with 25 block-pair and 220 periodic-example checks. Run `python verify.py`. [Script](verify.py) · [Recorded output](verification.txt). Version 1.0 contains the mathematical proofs and finite checks. Lean formalization and external peer review are pending.

PDF SHA-256 `1acac6cdd243b6ac06adeeb24620219c73c9c7d5c6e9f7c710bd4d6fcd17e9e6`.

## Citation

Zirun Nie. A word-complexity threshold for omega-stability in colored successor structures. Preprint, version 1.0, 6 December 2026. https://ghoulrabbit.github.io/omega-stability-colored-successor/
