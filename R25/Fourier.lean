module

public import R25.Base

@[expose] public section

set_option autoImplicit true
set_option relaxedAutoImplicit true

open Finset Module
namespace R25
open scoped Classical
variable {V : Type} [AddCommGroup V] [Module K V] [Finite V]

instance finiteForm : Finite (Form V) :=
  Finite.of_injective (fun f : Form V => (f : V → K)) (fun _ _ h => LinearMap.ext (congrFun h))

noncomputable def forms (V : Type) [AddCommGroup V] [Module K V] [Finite V] :
    Finset (Form V) := @univ _ (Fintype.ofFinite _)

@[simp] theorem mem_forms (u : Form V) : u ∈ forms V := by exact @mem_univ _ (Fintype.ofFinite _) u

theorem card_forms : (forms V).card = 2 ^ finrank K V := by
  let := Fintype.ofFinite (Form V)
  rw [show forms V = univ by ext; simp, card_univ, size]
  simp [Form]

def χ (u : Form V) (x : V) : ℤ := if u x = 0 then 1 else -1
def spec (A : Finset V) (u : Form V) : ℤ := ∑ x ∈ A, χ u x

omit [Finite V] in
@[simp] theorem spec_zero (A : Finset V) : spec A 0 = A.card := by simp [spec, χ]

omit [Finite V] in
theorem chi_add (u : Form V) (x y : V) : χ u (x+y) = χ u x * χ u y := by
  unfold χ
  rw [map_add]
  rcases bit (u x) with e|e <;> rcases bit (u y) with l|l <;> rw [e,l] <;> decide

omit [Finite V] in
theorem add_chi (u v : Form V) (x : V) : χ (u+v) x = χ u x * χ v x := by
  unfold χ
  rw [LinearMap.add_apply]
  rcases bit (u x) with e|e <;> rcases bit (v x) with l|l <;> rw [e,l] <;> decide

theorem orth (x : V) :
    ∑ u ∈ forms V, χ u x = if x = 0 then ((forms V).card : ℤ) else 0 := by
  split
  · subst x; simp [χ]
  next hx =>
    obtain ⟨v,hv⟩ := Module.Projective.exists_dual_eq_one K hx
    have e : ∑ u ∈ forms V, χ (u+v) x = ∑ u ∈ forms V, χ u x := by
      apply sum_bij' (fun u _ => u+v) (fun u _ => u+v) <;>
        intros <;> simp [add_assoc]
    have hn : χ v x = -1 := by simp [χ,hv]
    simp only [add_chi, hn, mul_neg, mul_one, sum_neg_distrib] at e
    omega

omit [Finite V] in
theorem spectrum (A : Finset V) (u : Form V) :
    spec A u = 2 * (cut A u).card - (A.card : ℤ) := by
  have e : ((cut A u).card : ℤ) = ∑ x ∈ A, if u x = 0 then (1 : ℤ) else 0 := by
    rw [← sum_filter]; simp [cut]
  rw [e, mul_sum, show (A.card : ℤ) = ∑ _ ∈ A, (1 : ℤ) by simp, ← sum_sub_distrib]
  apply sum_congr rfl
  intro x _
  unfold χ
  split <;> norm_num

theorem m1 {A : Finset V} (h : Cap A) : ∑ u ∈ forms V, spec A u = 0 := by
  unfold spec
  rw [sum_comm]
  apply sum_eq_zero
  intro x hx
  rw [orth, ite_eq_right (show x ≠ 0 by rintro rfl; exact h.nz hx)]

theorem m2 (A : Finset V) :
    ∑ u ∈ forms V, spec A u ^ 2 = ((forms V).card : ℤ) * A.card := by
  simp only [spec, sq, sum_mul, mul_sum, ← chi_add]
  rw [sum_comm]
  trans ∑ _ ∈ A, ((forms V).card : ℤ)
  · apply sum_congr rfl
    intro x hx
    rw [sum_comm, sum_eq_single_of_mem x hx]
    · simp [orth]
    · intro y _ hy
      rw [orth, ite_eq_right (mt (sum_zero y x).mp hy)]
  · simp [mul_comm]

theorem weighted_zero {A : Finset V} {p : V} (h : ∀ x ∈ A, ∀ y ∈ A, x+y ≠ p) :
    ∑ u ∈ forms V, χ u p * spec A u ^ 2 = 0 := by
  simp only [spec, sq, sum_mul, mul_sum, ← chi_add]
  rw [sum_comm]
  apply sum_eq_zero
  intro x hx
  rw [sum_comm]
  apply sum_eq_zero
  intro y hy
  rw [orth, ite_eq_right (mt (sum_zero p _).mp (Ne.symm (h y hy x hx)))]

theorem mixed {B C : Finset V} (h : ∀ x ∈ C, ∀ y ∈ C, x+y ∉ B) :
    ∑ u ∈ forms V, spec B u * spec C u ^ 2 = 0 := by
  simp only [show ∀ u, spec B u = ∑ x ∈ B, χ u x from fun _ => rfl, sum_mul]
  rw [sum_comm]
  exact sum_eq_zero fun p hp => weighted_zero fun x hx y hy e => h x hx y hy (e.symm ▸ hp)

theorem m3 {A : Finset V} (h : Cap A) : ∑ u ∈ forms V, spec A u ^ 3 = 0 := by
  simpa only [← pow_succ'] using mixed (B := A) (C := A) h

def Minimal (A : Finset V) (u : Form V) : Prop :=
  u ≠ 0 ∧ ∀ v : Form V, v ≠ 0 → (cut A u).card ≤ (cut A v).card

theorem minimum (A : Finset V) (hd : 0 < finrank K V) : ∃ u, Minimal A u := by
  obtain ⟨v,hv⟩ := formExists hd
  obtain ⟨u,hu,e⟩ := exists_min_image ((forms V).erase 0) (fun u => (cut A u).card)
    ⟨v,by simp [hv]⟩
  exact ⟨u,(mem_erase.mp hu).1,fun w hw => e w (by simp [hw])⟩

/-- The minimum red hyperplane size h satisfies 2h(N-a) ≤ a(N-2a). -/
theorem sectionBound {A : Finset V} (h : Cap A) (ha : 0 < A.card)
    {u : Form V} (hm : Minimal A u) :
    2 * ((cut A u).card : ℤ) * ((forms V).card - (A.card : ℤ)) ≤
      A.card * ((forms V).card - 2 * (A.card : ℤ)) := by
  let t : ℤ := 2 * (cut A u).card - (A.card : ℤ)
  have he : ∑ v ∈ (forms V).erase 0, t * spec A v ^ 2 ≤
      ∑ v ∈ (forms V).erase 0, spec A v ^ 3 := by
    apply sum_le_sum
    intro v hv
    have l : t ≤ spec A v := by
      rw [spectrum]; unfold t
      have := hm.2 v (mem_erase.mp hv).1
      omega
    rw [show spec A v ^ 3 = spec A v * spec A v ^ 2 by ring]
    exact mul_le_mul_of_nonneg_right l (sq_nonneg _)
  rw [← mul_sum, sum_erase_eq_sub (mem_forms _), sum_erase_eq_sub (mem_forms _),
    m2, m3 h, spec_zero] at he
  apply le_of_mul_le_mul_left _ (show (0:ℤ) < A.card by omega)
  unfold t at he
  linarith only [he]

end R25

#print axioms R25.mem_forms
#print axioms R25.card_forms
#print axioms R25.spec_zero
#print axioms R25.chi_add
#print axioms R25.add_chi
#print axioms R25.orth
#print axioms R25.spectrum
#print axioms R25.m1
#print axioms R25.m2
#print axioms R25.weighted_zero
#print axioms R25.mixed
#print axioms R25.m3
#print axioms R25.minimum
#print axioms R25.sectionBound
