# Ramsey multiplicity of apices of trees and forests

For every finite tree $T$ and positive integer $k$, the apex extension $T^{+k}$ has Ramsey multiplicity constant $2^{1-e(T^{+k})}$. The same conclusion holds for a forest on $n$ vertices with $q\ge 1$ components when $n\ge 2q$. The extension adjoins $k$ independent vertices and joins each of them to every original vertex. This Lean formalization proves the lower bound for every sufficiently large two-coloured complete graph and the matching upper bound by finite averaging. [Hao Chen, arXiv:2610.29469](https://arxiv.org/abs/2610.29469)

## Compared results

The namespace is `TreeApicesCommonality`. Write $t(H,G)$ for homomorphism density and $m(H,G)=t(H,G)+t(H,G^c)$ for its sum over the two colours.

| Declaration in `Solution` | Statement |
| --- | --- |
| `forest_apex_key_inequality` | Lemma 3.1 on every nonempty finite host, with the edge exponent $(n-2q)+q(k-1)$. |
| `forest_apex_two_colour` | Finite asymptotic Lemma 3.2. For every $\varepsilon>0$ and all sufficiently large $N$, every colouring satisfies $m(F^{+k},G)\ge 2^{1-q}m(P_2,G)^{e(F^{+k})-q}-\varepsilon$. |
| `forest_apex_common` | Theorem 1.3 for forests of average degree at least one, including qualifying forests with isolated vertices. |
| `tree_apex_common` | Theorem 1.2, including the one-vertex tree. |
| `ramsey_multiplicity_upper_bound` | For every finite source graph and every $N\ge1$, some colouring has at most $2^{1-e(H)}N^{v(H)}$ labelled monochromatic copies. |

## Proof

The entropy is a finite sum using natural logarithms. `Gluing.lean` joins two distributions that share a marginal. `ForestLaw.lean` removes a leaf, appends its label conditionally on its neighbour and the apex tuple, then combines the tree components conditionally on that tuple. `TriangleLaw.lean` samples a uniform ordered triangle and chooses the remaining book pages independently given the spine. The edge and two-edge path entropy estimates give Lemma 3.1 in `OneColour.lean`. Its natural-number edge exponent agrees with $n+q(k-3)$ under the theorem's hypotheses.

For a loopless host on $N>0$ vertices, counting ordered triples gives the exact correction
$$m(K_3,G)=\frac{3m(P_2,G)-1}{2}+\frac{1}{2N^2}.$$
The $N$ constant triples account for the last term. For $N\ge16$ the proof gets $m(K_3,G)\ge(1-16/N)m(P_2,G)^2$. Combining the colours by Hölder's inequality and letting this factor tend to one proves the uniform asymptotic statement in `TwoColour.lean`. A finite correction is necessary. For a monochromatic host $K_2$, the triangle density is zero while $m(P_2,K_2)^2=1/16$. [Goodman (1959)](https://doi.org/10.1080/00029890.1959.11989408)

In each colour, discarding non-injective vertex maps costs at most $N^v-(N)_v$, where $(N)_v$ counts injections. The ratio $(N)_v/N^v$ tends to one, giving the labelled-copy lower bound. For the one-vertex tree, the apex extension is a star and the sum of the two degree moments gives the bound directly. For the upper bound each vertex embedding fixes exactly one colour bit per source edge. [Grzesik, Lee, Lidický and Volec (2022)](https://doi.org/10.1017/S0963548322000074)

## Verification

The project targets Lean and Mathlib `v4.35.0-rc2`. `Challenge.lean` contains the five statement placeholders required by the comparator. `Solution.lean` imports the independent proof modules. The nine definitions and five theorem names are listed in `comparator.json`.

```sh
lake build
python3 scripts/check-lean-sources.py
ruby scripts/validate-formalization.rb
lake env leanchecker Solution
python3 -c 'import json; print("import Solution"); print(*("#print axioms " + n for n in json.load(open("comparator.json"))["theorem_names"]), sep="\n")' | lake env lean --stdin
```

The five checks above each exited with code 0. The source checker and `leanchecker Solution` produced no output. The metadata validator printed `formalization.yaml contains no TEMPLATE values`. The final build printed:

```text
⚠ [3126/3162] Replayed Challenge
warning: Challenge.lean:70:8: declaration uses `sorry`
warning: Challenge.lean:84:8: declaration uses `sorry`
warning: Challenge.lean:97:8: declaration uses `sorry`
warning: Challenge.lean:104:8: declaration uses `sorry`
warning: Challenge.lean:109:8: declaration uses `sorry`
Build completed successfully (3162 jobs).
```

The axiom audit printed:

```text
'TreeApicesCommonality.forest_apex_key_inequality' depends on axioms: [propext, Classical.choice, Quot.sound]
'TreeApicesCommonality.forest_apex_two_colour' depends on axioms: [propext, Classical.choice, Quot.sound]
'TreeApicesCommonality.forest_apex_common' depends on axioms: [propext, Classical.choice, Quot.sound]
'TreeApicesCommonality.tree_apex_common' depends on axioms: [propext, Classical.choice, Quot.sound]
'TreeApicesCommonality.ramsey_multiplicity_upper_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## License

Apache-2.0. Maintainer Eonwoo Yoo (yooeonwoo).
