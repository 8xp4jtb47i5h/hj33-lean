# HJ(3,3) ≥ 22 in Lean 4

The Hales–Jewett number `HJ(3,3)` is the least `n` such that every 3-colouring of `[3]^n` contains a
monochromatic combinatorial line. Y. Mouhib,
[*One-Weight Colorings, the Symmetric Class, and Lower Bounds for Hales–Jewett Numbers*](https://arxiv.org/abs/2607.02226)
(arXiv:2607.02226), raised the lower bound from 14 to 22 with a computer-assisted colouring.
This repository proves the bound in Lean with Mathlib's combinatorial lines:

```lean
theorem HJ33.exists_lineFree_coloring_21 :
    ∃ C : (Fin 21 → Fin 3) → Fin 3, ∀ l : Combinatorics.Line (Fin 3) (Fin 21), ¬ l.IsMono C
```

## The proof

- `HJ33/Reduction.lean`: colour a word `w ∈ [3]^n` by a cell `(b, c)` of the discrete simplex,
  `b` = number of `1`s and `c` = number of `2`s. A line with `A j` coordinates fixed to `j` and
  `K ≥ 1` free coordinates has points with `(A 1, A 2)`, `(A 1 + K, A 2)` and `(A 1, A 2 + K)` as
  cells, a *corner*. So the colouring is line-free when no corner
  `{(b, c), (b + k, c), (b, c + k)}`, `k ≥ 1`, `b + c + k ≤ n`, is monochromatic
  (`HJ33.no_mono_of_corner`, for every `n`). This is the reduction of the paper (Lemma lem:pattern)
  for the symmetric colourings.
- `HJ33/Cert21.lean`: a colouring of the 253 cells with `b + c ≤ 21`; the kernel checks all 1771
  corners (`decide +kernel` over a Boolean test).

The colouring was found for this formalization with the SAT solver kissat on the CNF produced by
`search/gen.cpp` (one variable per cell and colour, one clause per corner and colour; about 8
minutes), re-checked and turned into Lean by `search/mkcert.py`. It is independent of the
certificate recorded in the paper's source thesis.

Whether `HJ(3,3) ≥ 23` holds, i.e. whether the 276-cell instance for `n = 22` is satisfiable, is
open; the paper reports that solvers stall there.

## Repository map

- `Challenge.lean`: the statement (to audit).
- `Solution.lean`: the same statement, proved.
- `HJ33/Reduction.lean`, `HJ33/Cert21.lean`: the proof.
- `comparator.json`, `formalization.yaml`: Palomar metadata.

Build with `lake build`; `scripts/verify-comparator.sh` replays the proof through the Lean kernel,
nanoda and con-ron (all accept it locally; the build takes about 20 s).

## Submission

Submitted to the [Palomar registry](https://palomar-registry.org) through
https://submit.palomar-registry.org/.

## License

Apache-2.0.
