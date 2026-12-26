# WOWII Conjecture 177 — Tree & Complete Graph Variants (Lean 4 / Mathlib)

Unconditional, kernel-verified Lean 4 + Mathlib (`v4.36.0`) proofs of two special cases of
[Written on the Wall II, Conjecture 177](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html)
(E. DeLaVina, Conjectures of Graffiti.pc):

$$L_s(G) + b(G) \ge 2\alpha(G) + \sigma(G)$$

- `WrittenOnTheWallII.GraphConjecture177.conjecture177.variants.isTree`: every finite tree $G$ on $\ge 2$ vertices.
- `WrittenOnTheWallII.GraphConjecture177.conjecture177.variants.completeGraph`: every finite complete graph $K_n$ ($n \ge 2$), where equality holds ($n + 1 = n + 1$).

The definitions `Ls`, `largestInducedBipartiteSubgraphSize`, `b`, `degreeSequence`, and
`secondSmallestDegree` match
[`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures)
(`FormalConjectures/WrittenOnTheWallII/GraphConjecture177.lean` and `FormalConjecturesForMathlib`) verbatim.

> **Status note**: As of December 2026, `google-deepmind/formal-conjectures` has 0 Open/Closed/Merged PRs for `GraphConjecture177`. The upstream register notes an unreviewed proof submitted on 20 November 2026.

## Build & Verification

```bash
lake exe cache get
lake build
```

Verified with **0 errors, 0 `sorry`, 0 `native_decide`**, using only the standard axioms:

```
[propext, Classical.choice, Quot.sound]
```

## License

Apache-2.0 — see [LICENSE](LICENSE).
