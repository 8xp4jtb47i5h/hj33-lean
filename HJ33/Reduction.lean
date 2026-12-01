module

public import Mathlib

@[expose] public section

/-!
# From combinatorial lines to corners

A colouring of `[3]^n` that depends only on the numbers of `1`s and `2`s in a word is line-free as
soon as the induced colouring of the discrete simplex has no monochromatic corner
`{(b, c), (b + k, c), (b, c + k)}` with `k ≥ 1` and `b + c + k ≤ n`.

The reason: along a line `l` with `A j` coordinates fixed to `j` and `K ≥ 1` free coordinates,
the word `l x` contains `A j + [x = j] K` letters `j`.
-/

namespace HJ33

open Combinatorics

variable {n : ℕ}

/-- The number of letters `j` in the word `w`. -/
def cnt (w : Fin n → Fin 3) (j : Fin 3) : ℕ := (Finset.univ.filter (fun i => w i = j)).card

/-- The number of coordinates of `l` fixed to `j`. -/
def fixedCnt (l : Line (Fin 3) (Fin n)) (j : Fin 3) : ℕ :=
  (Finset.univ.filter (fun i => l.idxFun i = some j)).card

/-- The number of free coordinates of `l`. -/
def freeCnt (l : Line (Fin 3) (Fin n)) : ℕ :=
  (Finset.univ.filter (fun i => l.idxFun i = none)).card

theorem cnt_line (l : Line (Fin 3) (Fin n)) (x j : Fin 3) :
    cnt (l x) j = fixedCnt l j + if x = j then freeCnt l else 0 := by
  unfold cnt fixedCnt freeCnt
  split_ifs with h
  · subst h
    rw [← Finset.card_union_of_disjoint]
    · congr 1
      ext i
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      show (l.idxFun i).getD x = x ↔ _
      cases hi : l.idxFun i <;> simp
    · rw [Finset.disjoint_filter]
      intro i _ h1 h2
      rw [h1] at h2
      cases h2
  · rw [add_zero]
    congr 1
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    show (l.idxFun i).getD x = j ↔ _
    cases hi : l.idxFun i <;> simp [h]

theorem freeCnt_pos (l : Line (Fin 3) (Fin n)) : 0 < freeCnt l := by
  obtain ⟨i, hi⟩ := l.proper
  exact Finset.card_pos.2 ⟨i, by simp [hi]⟩

theorem cnt_one_add_cnt_two_le (w : Fin n → Fin 3) : cnt w 1 + cnt w 2 ≤ n := by
  unfold cnt
  rw [← Finset.card_union_of_disjoint]
  · calc _ ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_univ _
      _ = n := Finset.card_fin n
  · rw [Finset.disjoint_filter]
    intro i _ h1 h2
    rw [h1] at h2
    exact absurd h2 (by decide)

/-- The reduction: a corner-free colouring `cb` of the simplex gives a line-free colouring of
`[3]^n`. -/
theorem no_mono_of_corner (cb : ℕ → ℕ → Fin 3)
    (h : ∀ b c k, 1 ≤ k → b + c + k ≤ n → ¬ (cb b c = cb (b + k) c ∧ cb b c = cb b (c + k))) :
    ∀ l : Line (Fin 3) (Fin n), ¬ l.IsMono (fun w => cb (cnt w 1) (cnt w 2)) := by
  rintro l ⟨col, hc⟩
  have h0 := hc 0
  have h1 := hc 1
  have h2 := hc 2
  simp only [cnt_line] at h0 h1 h2
  simp only [Fin.reduceEq, ite_false, ite_true, add_zero] at h0 h1 h2
  have hle := cnt_one_add_cnt_two_le (l 1)
  rw [cnt_line, cnt_line] at hle
  simp only [Fin.reduceEq, ite_false, ite_true, add_zero] at hle
  exact h (fixedCnt l 1) (fixedCnt l 2) (freeCnt l) (freeCnt_pos l) (by omega)
    ⟨h0.trans h1.symm, h0.trans h2.symm⟩

end HJ33
