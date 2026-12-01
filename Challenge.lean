module

public import Mathlib

@[expose] public section

/-!
# A lower bound for the Hales–Jewett number HJ(3,3)

The Hales–Jewett number `HJ(3,3)` is the least `n` such that every 3-colouring of `[3]^n` contains
a monochromatic combinatorial line (Mathlib's `Combinatorics.Line`, `Combinatorics.Line.IsMono`;
existence is Mathlib's `Combinatorics.Line.exists_mono_in_high_dimension`). The record lower
bound `HJ(3,3) ≥ 22` (arXiv:2607.02226; previously `HJ(3,3) ≥ 14`) means: some 3-colouring of
`[3]^21` has no monochromatic line. That is the statement below.
-/

namespace HJ33

/-- There is a 3-colouring of `[3]^21` without a monochromatic combinatorial line; hence
`HJ(3,3) ≥ 22`. -/
theorem exists_lineFree_coloring_21 :
    ∃ C : (Fin 21 → Fin 3) → Fin 3, ∀ l : Combinatorics.Line (Fin 3) (Fin 21), ¬ l.IsMono C := by
  sorry

end HJ33
