# The Erdős matching conjecture

A Lean proof of the Erdős matching conjecture (EMC).

For all $k,t\ge 2$ and $n\ge kt$, every family $\mathcal F\subseteq\binom{[n]}{k}$ containing no $t$ pairwise disjoint sets satisfies

```math
|\mathcal{F}| \le \max\left\lbrace \binom{kt-1}{k},\, \binom{n}{k} - \binom{n-t+1}{k} \right\rbrace.
```


## Verification

Lean and Mathlib are pinned to v4.36.0. Run from the repository root.

```sh
lake exe cache get
LEAN_NUM_THREADS=8 lake build
```

[Solution.lean](Solution.lean) proves `EMC.erdosMatching` and prints its axioms. 

[Challenge.lean](Challenge.lean) states the same result using only Mathlib. Its single `sorry` is the statement placeholder for [Palomar](https://palomar-registry.org/how-to-submit). On Linux with Bubblewrap, run `lake comparator` to compare the two declarations.


## Background

The proof strategy used here comes from Rasmus Hjulskov's proof of EMC. See

- https://hexagonmath.org/2612.05983
- https://github.com/rasmushjulskov/erdos-matching-conjecture

The formalization provided here is a reconstruction and simplification of Hjulskov's proof. The two-layer induction relies on computational certificates verified by the Lean kernel across different parameter regions. The resulting inequalities rule out potential counterexamples and establish the conjectured bound.

[Sources, scope and authorship](formalization.yaml) · [Third-party credits](Vendor/README.md) · [Apache-2.0](LICENSE)






