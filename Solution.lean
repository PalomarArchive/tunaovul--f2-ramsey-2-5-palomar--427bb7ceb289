module

public import Mathlib
public import R25

/-!
# The binary subspace Ramsey number R(2,5)

The proof removes zero before applying the dimension-eight result.
In dimension seven the internal statement already excludes zero from the red set.
-/

public section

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
  constructor
  · intro A
    rcases R25.R₂_2_5.1 (A.erase 0) (Finset.notMem_erase _ _) with
      ⟨U, hU, h⟩ | ⟨U, hU, h⟩
    · exact Or.inl ⟨U, hU, fun x hx hn => (Finset.mem_erase.mp (h x hx hn)).2⟩
    · exact Or.inr ⟨U, hU, fun x hx hn ha => h x hx (Finset.mem_erase.mpr ⟨hn, ha⟩)⟩
  · intro h
    apply R25.R₂_2_5.2
    intro A h0
    rcases h A with red | ⟨U, hU, blue⟩
    · exact Or.inl red
    · refine Or.inr ⟨U, hU, fun x hx => ?_⟩
      by_cases hn : x = 0
      · exact hn ▸ h0
      · exact blue x hx hn

end SubspaceRamsey
