# Shumyatsky's theorem for alternating groups in Lean 4

A complete, `sorry`-free Lean 4 / Mathlib formalization of

> **Shumyatsky (2015), Theorem 3.1.** For every `n ≥ 5`, every element of the alternating group
> `Aₙ` is a commutator of two elements of `Aₙ` whose orders are coprime.

This is the alternating-group case of Problem 18.117 of the Kourovka Notebook. The statement in
[`Challenge.lean`](Challenge.lean) is verbatim the statement
`kourovka_18_117.variants.alternating` of
[formal-conjectures](https://github.com/google-deepmind/formal-conjectures/blob/cf95275ab9c511809aadb90ee53855a2c9054188/FormalConjectures/Kourovka/18_117.lean);
[`Solution.lean`](Solution.lean) proves it from the development in [`ShumyatskyAlt/`](ShumyatskyAlt).
Only the axioms `propext`, `Classical.choice` and `Quot.sound` are used.

## AI assistance

**This formalization was produced with substantial AI assistance**: the Lean code and the
proof route were written by an AI agent (Grok Bot) under the direction of the repository
owner, and checked by Lean. No human expert has reviewed the mathematics beyond what the
Lean kernel checks; the trusted surface is `Challenge.lean`.

## Compared declaration

Palomar's comparator configuration accepts only declaration names made of canonical identifier
components, and the upstream name contains the escaped component `«18.117»`. `Challenge.lean` and
`Solution.lean` therefore declare the upstream statement verbatim as
`Kourovka.«18.117».kourovka_18_117.variants.alternating` and restate it as
`Kourovka.kourovka_18_117_variants_alternating`, which is the declaration listed in
[`comparator.json`](comparator.json).

## Proof outline

The development follows the explicit permutation constructions in Shumyatsky's proof, with the
stronger conclusion that one factor has order dividing 4 and the other has odd order.

* **Core** (`Core.lean`): the standard `k`-cycle, the representation predicate (a commutator
  `⁅a, y⁆` where `a` has a prescribed sign and `a ^ 4 = 1`, and `y` has odd order), its
  closure under conjugation and under disjoint sums, a sign-flipping lemma that uses two spare
  points, the bridge from such representations to `alternatingGroup (Fin n)`, and the small
  finite base blocks.
* **Odd cycles** (`OddCycles.lean`): every odd cycle of length at least 5 is represented, for
  either prescribed sign.
* **Pairs of even cycles** (`EvenCyclePairs.lean`): every product of two disjoint even cycles is
  represented, for either sign, except that a product of two transpositions needs the positive
  sign.
* **Assembly** (`Main.lean`): a permutation is decomposed into disjoint cycles (including fixed
  points); the cycles are partitioned into odd cycles, pairs of even cycles and small blocks;
  the representations are combined, and the parity of the number of even cycles of an even
  permutation is used to dispatch the sign, for `n ≥ 5`.

## Build

```
lake exe cache get
lake build
```

Toolchain: `leanprover/lean4:v4.35.0-rc2`, Mathlib `v4.35.0-rc2` (see `lake-manifest.json`).

## Palomar

This repository is laid out for the [Palomar registry](https://palomar-registry.org/)
(`Challenge.lean`, `Solution.lean`, `comparator.json`, `formalization.yaml`); submissions go
through https://submit.palomar-registry.org/. CI runs Palomar's mechanical preflight.

## References

* P. Shumyatsky, *Commutators of elements of coprime orders in finite groups*,
  Forum Math. 27 (2015), 575–583; arXiv:1208.3177.
* *The Kourovka Notebook*, Problem 18.117.

## Licence

MIT (see `LICENSE`). The statement in `Challenge.lean` and `Solution.lean` is copied from
formal-conjectures (Apache-2.0).
