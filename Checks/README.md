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

## Applying the indexed theorem to the imported question

[Answer.lean](Answer.lean) imports the indexed theorem and applies the equivalence to it. Its conclusion is

```lean
¬ (type_of% Erdos672.erdos_672)
```

This is the negative answer to the question in the [unchanged upstream file](https://github.com/google-deepmind/formal-conjectures/blob/280e5a84ca27025aa43f8cc96d3ff972b7f4a3d6/FormalConjectures/ErdosProblems/672.lean). The development by [dawncx0825](https://github.com/dawncx0825/JSP-000546/tree/42df82f64f7d85cf791057d154f135521ba10885) supplies the number theory. It credits the [OpenAI/math project](https://github.com/openai/math/tree/d8a83e95f2784780115951f4e26343f0de305676/lean) and Michael Piscitelli’s four-squares proof. See its [provenance notes](https://github.com/dawncx0825/JSP-000546/blob/42df82f64f7d85cf791057d154f135521ba10885/lean/BUILD.md#provenance) and its own [finite-set derivation](https://github.com/dawncx0825/JSP-000546/blob/42df82f64f7d85cf791057d154f135521ba10885/checks/Answer.lean).

An independent source build on 21 December 2026 checked 232 local Lean files and 810 locked OpenAI files with Lean 4.34.1. All nine dependency revisions matched the versions used for Formal Conjectures. The final [audit](audit-672.txt) reports the ordinary three axioms for both the original theorem and the answer to the imported question. This was a build from source with cached mathlib dependencies. The award submission and any registry review are separate processes.

To reproduce the last step, first follow the [upstream build instructions](https://github.com/dawncx0825/JSP-000546/blob/42df82f64f7d85cf791057d154f135521ba10885/lean/BUILD.md) at the pinned revision. Set `JSP` to the absolute path of that checkout’s `lean` directory. From the root of this branch, after the commands above, run

```sh
export JSP
lake env bash -eu -c '
  out=$(mktemp -d)
  lean -DwarningAsError=true -R Checks -o "$out/Comparison.olean" Checks/Comparison.lean
  export LEAN_PATH="$out:$JSP/.lake/build/lib/lean:$LEAN_PATH"
  lean -DwarningAsError=true Checks/Answer.lean
'
```

OpenAI Codex assisted with the comparisons and independent build.
