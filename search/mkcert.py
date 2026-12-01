"""Emit HJ33/Cert<n>.lean from a kissat model of hj33-search/gen.cpp's CNF (var(x,y,c) = 3*id(x,y)+c+1,
cells (x,y) with x+y <= n, x outer). Re-checks the colouring independently before writing.
usage (from the repository root): python3 search/mkcert.py n kissat_output"""
import sys
n = int(sys.argv[1])
true = set()
for line in open(sys.argv[2]):
    if line.startswith("v "):
        true.update(int(t) for t in line.split()[1:] if int(t) > 0)
cells = [(x, y) for x in range(n + 1) for y in range(n + 1 - x)]
idx = {c: i for i, c in enumerate(cells)}
col = {}
for (x, y), i in idx.items():
    cs = [c for c in range(3) if 3 * i + c + 1 in true]
    assert cs, f"cell {(x, y)} uncoloured"
    col[(x, y)] = cs[0]
bad = sum(1 for x in range(n + 1) for y in range(n + 1 - x) for k in range(1, n + 1 - x - y + 1)
          if x + y + k <= n and col[(x, y)] == col[(x + k, y)] == col[(x, y + k)])
assert bad == 0, f"{bad} monochromatic corners"
ncorners = sum(1 for x in range(n + 1) for y in range(n + 1 - x) for k in range(1, n + 1) if x + y + k <= n)
rows = ["[" + ", ".join(str(col[(b, c)]) for c in range(n + 1 - b)) + "]" for b in range(n + 1)]
out = f"""module

public import HJ33.Reduction

@[expose] public section

/-!
# A line-free 3-colouring of `[3]^{n}`

`tbl` colours the cells `(b, c)`, `b + c ≤ {n}`, of the discrete simplex (row `b`, entry `c`); no
corner `{{(b, c), (b + k, c), (b, c + k)}}` with `k ≥ 1` is monochromatic ({ncorners} corners, checked
by the kernel). Colouring a word by the cell (number of `1`s, number of `2`s) gives a 3-colouring
of `[3]^{n}` without monochromatic combinatorial lines (`HJ33.no_mono_of_corner`).
-/

namespace HJ33.Cert{n}

open Combinatorics

/-- The colours of the simplex cells, row `b` listing `c = 0, 1, …, {n} - b`. -/
def tbl : List (List (Fin 3)) := [
  {(','+chr(10)+'  ').join(rows)}]

/-- The colour of cell `(b, c)`. -/
def cb (b c : ℕ) : Fin 3 := (tbl.getD b []).getD c 0

/-- The corner test for scale `k` at base `(b, c)`, as a Boolean. -/
def ok (b c k : ℕ) : Bool :=
  !(decide (1 ≤ k) && decide (b + c + k ≤ {n})) || !(cb b c == cb (b + k) c && cb b c == cb b (c + k))

theorem ok_all : ∀ b < {n + 1}, ∀ c < {n + 1}, ∀ k < {n + 1}, ok b c k = true := by
  decide +kernel

theorem corner_free : ∀ b c k, 1 ≤ k → b + c + k ≤ {n} →
    ¬ (cb b c = cb (b + k) c ∧ cb b c = cb b (c + k)) := by
  intro b c k hk hs h
  have := ok_all b (by omega) c (by omega) k (by omega)
  simp [ok, hk, hs, h.1] at this
  exact this (h.1.symm.trans h.2)

/-- The colouring of `[3]^{n}`. -/
def C (w : Fin {n} → Fin 3) : Fin 3 := cb (cnt w 1) (cnt w 2)

theorem lineFree : ∀ l : Line (Fin 3) (Fin {n}), ¬ l.IsMono C :=
  no_mono_of_corner cb corner_free

end HJ33.Cert{n}
"""
open(f"HJ33/Cert{n}.lean", "w").write(out)
print(f"wrote HJ33/Cert{n}.lean: {len(cells)} cells, {ncorners} corners, 0 monochromatic")
