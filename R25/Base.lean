module

public import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.FieldTheory.Finiteness
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.CharP.Two
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Abel

@[expose] public section

set_option autoImplicit true
set_option relaxedAutoImplicit true

open Finset Module
namespace R25
abbrev K := ZMod 2
abbrev Vec (n : ℕ) := Fin n → K
abbrev Form (V : Type) [AddCommGroup V] [Module K V] := V →ₗ[K] K
variable {V : Type} [AddCommGroup V] [Module K V]

/-- The red set has empty intersection with its sumset. -/
def Cap (A : Finset V) : Prop := ∀ x ∈ A, ∀ y ∈ A, x + y ∉ A

def Hits (A : Finset V) (d : ℕ) : Prop :=
  ∀ U : Submodule K V, finrank K U = d → ∃ x ∈ A, x ∈ U

/-- Colour only nonzero vectors. A red plane contains three red points,
and a blue five-space is disjoint from the entire red set. -/
def Ramsey (n : ℕ) : Prop :=
  ∀ A : Finset (Vec n), 0 ∉ A →
    (∃ U : Submodule K (Vec n), finrank K U = 2 ∧ ∀ x ∈ U, x ≠ 0 → x ∈ A) ∨
    (∃ U : Submodule K (Vec n), finrank K U = 5 ∧ ∀ x ∈ U, x ∉ A)

theorem bit (x : K) : x = 0 ∨ x = 1 := by
  fin_cases x
  · exact Or.inl rfl
  · exact Or.inr rfl

@[simp] theorem twice (x : V) : x + x = 0 := by
  simpa [add_smul] using congrArg (fun a : K => a • x) (show (1 : K) + 1 = 0 by decide)

@[simp] theorem cancel (x y : V) : x + (x + y) = y := by rw [← add_assoc, twice, zero_add]

theorem sum_zero (x y : V) : x + y = 0 ↔ x = y := by
  constructor
  · intro e
    rw [← cancel x y, e, add_zero]
  · rintro rfl
    exact twice _

theorem Cap.nz {A : Finset V} (h : Cap A) : 0 ∉ A := by
  intro m
  exact h 0 m 0 m (by simpa)

variable [Finite V]

theorem dimKer {f : Form V} (hf : f ≠ 0) :
    finrank K (LinearMap.ker f) + 1 = finrank K V := by
  have h := f.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr (LinearMap.surjective_iff_ne_zero.mpr hf),
    finrank_top, finrank_self] at h
  omega

theorem formExists (hd : 0 < finrank K V) : ∃ f : Form V, f ≠ 0 := by
  apply (finrank_pos_iff_exists_ne_zero (R := K)).mp
  simpa [Form, finrank_linearMap] using hd

theorem size (V : Type) [AddCommGroup V] [Module K V] [Fintype V] :
    Fintype.card V = 2 ^ finrank K V := by
  rw [Module.card_eq_pow_finrank (K := K), ZMod.card]

omit [Finite V]

noncomputable def cut (A : Finset V) (f : Form V) :=
  A.filter fun x => f x = 0

noncomputable def inside (A : Finset V) (f : Form V) : Finset (LinearMap.ker f) :=
  (cut A f).attach.map ⟨fun x : {v // v ∈ cut A f} => ⟨x.val, (mem_filter.mp x.property).2⟩,
    fun _ _ e => Subtype.ext (congrArg (fun y : LinearMap.ker f => y.val) e)⟩

@[simp] theorem mem_inside {A : Finset V} {f : Form V} {x : LinearMap.ker f} :
    x ∈ inside A f ↔ x.val ∈ A := by
  simp only [inside, mem_map, mem_attach, true_and, Subtype.ext_iff]
  exact ⟨by rintro ⟨y,e⟩; rw [← e]; exact (mem_filter.mp y.property).1,
    fun h => ⟨⟨x, mem_filter.mpr ⟨h,x.property⟩⟩, rfl⟩⟩

@[simp] theorem card_inside (A : Finset V) (f : Form V) :
    (inside A f).card = (cut A f).card := by simp [inside]

theorem Cap.ins {A : Finset V} (h : Cap A) (f : Form V) : Cap (inside A f) :=
  fun _ hx _ hy hz => h _ (mem_inside.mp hx) _ (mem_inside.mp hy) (mem_inside.mp hz)

theorem Hits.ins {A : Finset V} {d : ℕ} (h : Hits A d) (f : Form V) :
    Hits (inside A f) d := by
  intro U hu
  obtain ⟨x,hx,y,hy,rfl⟩ := h (U.map (LinearMap.ker f).subtype)
    ((Submodule.finrank_map_subtype_eq _ _).trans hu)
  exact ⟨y,mem_inside.mpr hx,hy⟩

end R25

#print axioms R25.bit
#print axioms R25.twice
#print axioms R25.cancel
#print axioms R25.sum_zero
#print axioms R25.Cap.nz
#print axioms R25.dimKer
#print axioms R25.formExists
#print axioms R25.size
#print axioms R25.mem_inside
#print axioms R25.card_inside
#print axioms R25.Cap.ins
#print axioms R25.Hits.ins
