module

public import HJ33.Reduction

@[expose] public section

/-!
# A line-free 3-colouring of `[3]^21`

`tbl` colours the cells `(b, c)`, `b + c ≤ 21`, of the discrete simplex (row `b`, entry `c`); no
corner `{(b, c), (b + k, c), (b, c + k)}` with `k ≥ 1` is monochromatic (1771 corners, checked
by the kernel). Colouring a word by the cell (number of `1`s, number of `2`s) gives a 3-colouring
of `[3]^21` without monochromatic combinatorial lines (`HJ33.no_mono_of_corner`).
-/

namespace HJ33.Cert21

open Combinatorics

/-- The colours of the simplex cells, row `b` listing `c = 0, 1, …, 21 - b`. -/
def tbl : List (List (Fin 3)) := [
  [0, 1, 0, 2, 2, 1, 0, 2, 1, 0, 2, 1, 0, 2, 1, 0, 2, 1, 0, 0, 2, 1],
  [1, 2, 1, 0, 0, 2, 1, 0, 2, 1, 0, 2, 1, 0, 2, 1, 0, 2, 2, 2, 0],
  [2, 0, 2, 1, 1, 0, 2, 1, 0, 2, 1, 0, 2, 1, 0, 2, 1, 1, 0, 2],
  [2, 2, 1, 0, 1, 2, 1, 1, 0, 2, 0, 2, 1, 0, 0, 2, 2, 1, 0],
  [0, 0, 2, 1, 1, 1, 2, 1, 1, 0, 2, 0, 2, 2, 0, 1, 0, 2],
  [1, 1, 0, 2, 2, 1, 0, 0, 1, 1, 0, 2, 0, 2, 0, 2, 1],
  [2, 2, 1, 0, 0, 0, 1, 1, 2, 1, 1, 0, 2, 2, 1, 0],
  [0, 0, 2, 1, 2, 0, 2, 1, 0, 0, 1, 1, 1, 0, 2],
  [1, 1, 0, 2, 2, 2, 1, 2, 1, 0, 0, 0, 2, 1],
  [2, 2, 1, 0, 1, 0, 2, 0, 2, 1, 2, 1, 0],
  [0, 2, 2, 1, 1, 1, 0, 2, 1, 1, 0, 2],
  [0, 1, 0, 2, 0, 2, 1, 2, 0, 2, 1],
  [1, 2, 1, 0, 1, 2, 2, 2, 1, 0],
  [2, 0, 2, 1, 1, 0, 1, 0, 2],
  [0, 1, 0, 2, 0, 0, 2, 1],
  [1, 2, 1, 0, 2, 1, 0],
  [2, 0, 2, 2, 0, 2],
  [0, 1, 1, 0, 1],
  [1, 0, 2, 1],
  [1, 1, 0],
  [2, 0],
  [0]]

/-- The colour of cell `(b, c)`. -/
def cb (b c : ℕ) : Fin 3 := (tbl.getD b []).getD c 0

/-- The corner test for scale `k` at base `(b, c)`, as a Boolean. -/
def ok (b c k : ℕ) : Bool :=
  !(decide (1 ≤ k) && decide (b + c + k ≤ 21)) || !(cb b c == cb (b + k) c && cb b c == cb b (c + k))

theorem ok_all : ∀ b < 22, ∀ c < 22, ∀ k < 22, ok b c k = true := by
  decide +kernel

theorem corner_free : ∀ b c k, 1 ≤ k → b + c + k ≤ 21 →
    ¬ (cb b c = cb (b + k) c ∧ cb b c = cb b (c + k)) := by
  intro b c k hk hs h
  have := ok_all b (by omega) c (by omega) k (by omega)
  simp [ok, hk, hs, h.1] at this
  exact this (h.1.symm.trans h.2)

/-- The colouring of `[3]^21`. -/
def C (w : Fin 21 → Fin 3) : Fin 3 := cb (cnt w 1) (cnt w 2)

theorem lineFree : ∀ l : Line (Fin 3) (Fin 21), ¬ l.IsMono C :=
  no_mono_of_corner cb corner_free

end HJ33.Cert21
