module

public import HJ33

@[expose] public section

/-! # Proved solution -/

namespace HJ33

/-- There is a 3-colouring of `[3]^21` without a monochromatic combinatorial line; hence
`HJ(3,3) ≥ 22`. -/
theorem exists_lineFree_coloring_21 :
    ∃ C : (Fin 21 → Fin 3) → Fin 3, ∀ l : Combinatorics.Line (Fin 3) (Fin 21), ¬ l.IsMono C :=
  ⟨Cert21.C, Cert21.lineFree⟩

end HJ33
