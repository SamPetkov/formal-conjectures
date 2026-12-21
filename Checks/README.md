# Two checks of Erdős problem statements

These proofs import the declarations in Formal Conjectures and refer to their types using `type_of%`. Neither proof uses an unproved assertion as a premise. The branch includes the proposed [sharp limit for problem 625](../FormalConjectures/ErdosProblems/625.lean). The file for [problem 672](../FormalConjectures/ErdosProblems/672.lean) is unchanged.

## 625 · The gap between two colouring numbers

A colour class in a co-colouring may be a clique or an independent set. Formal Conjectures describes this with induced graphs and an infimum in the extended natural numbers. The [December proof](https://github.com/SamPetkov/Erdos/blob/449e0c45eeaf8b35273a827cc3c95a78333da214/625/formalization/Erdos625HPSelfContained.lean#L148216) uses a minimum over finite colourings.

[Zeta.lean](Zeta.lean) identifies the two numbers, including for the graph with no vertices. It then proves that the new statement is equivalent to the paper's formulation. For graphs with the prescribed marginals on any one probability space, multiplying the gap by $(\log_2 n)^3/n$ gives a limit of $1/4$ almost surely and in every finite $L^p$ with $p\ge 1$. The conditions on the moments include integrability. This check compares statements across toolchains. The proof of the limit itself is in the [original project](https://arxiv.org/abs/2608.30604v3).

## 672 · Products along arithmetic progressions

The question asks whether a perfect power **can** occur. [dawncx0825’s indexed theorem](https://github.com/dawncx0825/JSP-000546/blob/42df82f64f7d85cf791057d154f135521ba10885/lean/JSP546/Erdos672.lean#L18-L31) rules it out. [Comparison.lean](Comparison.lean) proves that the two statements are exact negations.

The condition $d>0$ ensures that $i\mapsto a+id$ is injective. Consequently the image of the first $k$ indices has $k$ elements and its product includes each term once. Conversely, every finite set in the question is that image by the definition of an arithmetic progression. The comparison works for each pair of parameters before imposing $k\ge4$ and $\ell\ge2$. The indexed theorem and its proof belong to the [JSP-000546 project](https://github.com/dawncx0825/JSP-000546). This comparison alone establishes no new case of the number-theoretic result.

## Reproduce the checks

From the root of this branch with Lean 4.34.1 installed, run

```sh
lake exe cache get
lake --wfail build 'FormalConjectures.ErdosProblems.«625»' 'FormalConjectures.ErdosProblems.«672»'
lake env lean -DautoImplicit=false -DwarningAsError=true Checks/Zeta.lean
lake env lean -DwarningAsError=true Checks/Comparison.lean
```

The two files print the axioms of their results. Each list contains just `propext`, `Classical.choice` and `Quot.sound`. The two independent proof projects are unnecessary for these equivalence checks.
