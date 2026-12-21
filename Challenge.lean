module

public import Mathlib

/-!
# The binary subspace Ramsey number R(2,5)

Colour the nonzero vectors red inside `A` and blue outside it. A red plane
or a blue subspace of dimension five is forced in dimension eight.
In dimension seven some colouring avoids both.
-/

@[expose] public section

namespace SubspaceRamsey

theorem ramsey_two_five :
    (∀ A : Finset (Fin 8 → ZMod 2),
      (∃ U : Submodule (ZMod 2) (Fin 8 → ZMod 2), Module.finrank (ZMod 2) U = 2 ∧
        ∀ x ∈ U, x ≠ 0 → x ∈ A) ∨
      (∃ U : Submodule (ZMod 2) (Fin 8 → ZMod 2), Module.finrank (ZMod 2) U = 5 ∧
        ∀ x ∈ U, x ≠ 0 → x ∉ A)) ∧
    ¬ (∀ A : Finset (Fin 7 → ZMod 2),
      (∃ U : Submodule (ZMod 2) (Fin 7 → ZMod 2), Module.finrank (ZMod 2) U = 2 ∧
        ∀ x ∈ U, x ≠ 0 → x ∈ A) ∨
      (∃ U : Submodule (ZMod 2) (Fin 7 → ZMod 2), Module.finrank (ZMod 2) U = 5 ∧
        ∀ x ∈ U, x ≠ 0 → x ∉ A)) := by
  sorry

end SubspaceRamsey
