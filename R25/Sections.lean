module

public import R25.Fourier

@[expose] public section

set_option autoImplicit true
set_option relaxedAutoImplicit true

open Finset Module
namespace R25
open scoped Classical
variable {V : Type} [AddCommGroup V] [Module K V] [Finite V]

variable {A : Finset V} {u : Form V} {e : V}
noncomputable def outside (A : Finset V) (u : Form V) (e : V) : Finset (LinearMap.ker u) :=
  (Set.finite_univ (α := ↥(LinearMap.ker u))).toFinset.filter fun x => e + x.val ∈ A

@[simp] theorem mem_out {x : LinearMap.ker u} : x ∈ outside A u e ↔ e + x.val ∈ A := by
  simp [outside]

theorem separate (h : Cap A) (u : Form V) (e : V) :
    ∀ x ∈ outside A u e, ∀ y ∈ outside A u e, x+y ∉ inside A u := by
  intro x hx y hy hz
  apply h _ (mem_out.mp hx) _ (mem_out.mp hy)
  rw [add_add_add_comm, twice, zero_add]
  exact mem_inside.mp hz

theorem splitSum (he : u e = 1) (A : Finset V) (g : V → ℤ) :
    ∑ x ∈ A, g x = (∑ x ∈ inside A u, g x.val) + ∑ x ∈ outside A u e, g (e + x.val) := by
  rw [← sum_filter_add_sum_filter_not A (fun x => u x = 0)]
  congr 1
  · symm
    apply sum_bij (fun x _ => x.val)
    · exact fun x hx => mem_filter.mpr ⟨mem_inside.mp hx,x.property⟩
    · exact fun _ _ _ _ h => Subtype.ext h
    · intro x hx
      obtain ⟨a,b⟩ := mem_filter.mp hx
      exact ⟨⟨x,b⟩,mem_inside.mpr a,rfl⟩
    · intros; rfl
  · symm
    apply sum_bij (fun x _ => e+x.val)
    · intro x hx
      exact mem_filter.mpr ⟨mem_out.mp hx, by
        rw [map_add,he,show u x.val = 0 from x.property,add_zero]; decide⟩
    · exact fun _ _ _ _ h => Subtype.ext (add_left_cancel h)
    · intro x hx
      obtain ⟨a,b⟩ := mem_filter.mp hx
      have k : u (e+x) = 0 := by rw [map_add, he, (bit _).resolve_left b]; decide
      exact ⟨⟨e+x,k⟩,mem_out.mpr (by simpa),cancel e x⟩
    · intros; rfl

theorem splitCard (he : u e = 1) (A : Finset V) :
    A.card = (inside A u).card + (outside A u e).card := by
  have h := splitSum he A (fun _ => 1)
  simp only [sum_const, nsmul_eq_mul, mul_one] at h
  omega

def Bounds (B C : Finset V) : Prop :=
  ∀ v : Form V, v ≠ 0 → |spec C v| ≤ (C.card : ℤ) - B.card + spec B v

theorem weightedBound (he : u e = 1) (hm : Minimal A u) :
    Bounds (inside A u) (outside A u e) := by
  intro v hv
  have aux (w : Form V) (hw : w.comp (LinearMap.ker u).subtype = v) :
      2 * ((inside A u).card : ℤ) - A.card ≤
        spec (inside A u) v + χ w e * spec (outside A u e) v := by
    have hne : w ≠ 0 := by rintro rfl; exact hv hw.symm
    have h := hm.2 w hne
    have k : 2 * ((inside A u).card : ℤ) - A.card ≤ spec A w := by
      rw [spectrum,card_inside]; omega
    have hw' (x : LinearMap.ker u) : χ w x.val = χ v x := by rw [← hw]; rfl
    unfold spec at *
    rw [splitSum he A] at k
    simp only [chi_add, hw', ← mul_sum] at k
    exact k
  obtain ⟨w,hw⟩ := v.exists_extend
  have l := aux w hw
  have r := aux (w+u) (by
    ext x
    change w x.val + u x.val = v x
    rw [show u x.val = 0 from x.property, add_zero, ← hw]; rfl)
  rw [add_chi,show χ u e = -1 by simp [χ, he],mul_neg_one,neg_mul] at r
  have k := splitCard he A
  have d : χ w e = 1 ∨ χ w e = -1 := by unfold χ; split <;> simp
  rcases d with d|d <;> rw [d] at l r <;> simp only [neg_mul,one_mul] at l r <;>
    rw [abs_le] <;> omega

omit [Finite V] in
theorem prodChi (u : Form V) (S : Finset V) :
    ∏ x ∈ S, χ u x = χ u (∑ x ∈ S, x) := by
  induction S using Finset.induction_on with
  | empty => simp [χ]
  | @insert x S h ih => rw [prod_insert h,sum_insert h,chi_add,ih]

/-- Expand the product of 1 - χ over A and sum over the dual. The empty
subset contributes positively, so some zero-sum subset has odd size. -/
theorem oddSet (A : Finset V) (hit : ∀ u : Form V, ∃ x ∈ A, u x = 0) :
    ∃ S ⊆ A, (∑ x ∈ S, x) = 0 ∧ S.card % 2 = 1 := by
  have h (u : Form V) : ∑ S ∈ A.powerset, (-1:ℤ)^S.card * χ u (∑ x ∈ S, x) = 0 := by
    have l : ∏ x ∈ A, ((1:ℤ) - χ u x) = 0 := by
      obtain ⟨x,hx,k⟩ := hit u
      exact prod_eq_zero hx (by simp [χ,k])
    rw [prod_sub] at l
    simpa only [prod_const_one,mul_one,prodChi] using l
  have k := sum_eq_zero (s := forms V) (fun u _ => h u)
  rw [sum_comm] at k
  simp only [← mul_sum, orth] at k
  by_contra! bad
  have pos : (0:ℤ) < ∑ S ∈ A.powerset, (-1:ℤ)^S.card *
      (if (∑ x ∈ S, x) = 0 then ((forms V).card : ℤ) else 0) := by
    apply sum_pos' _ ⟨∅,by simp,by simp [card_forms]⟩
    intro S hS
    split
    next hs =>
      have t := bad S (mem_powerset.mp hS) hs
      rw [show S.card = 2*(S.card/2) by omega, pow_mul]
      simp
    · simp
  exact (ne_of_gt pos) k

def Five (A : Finset V) : Prop :=
  ∃ Q ⊆ A, Q.card = 5 ∧ ∑ x ∈ Q, x = 0

theorem circuit {B : Finset V} (hb : Cap B) (hh : Hits B 5) (hd : finrank K V = 6)
    (small : B.card ≤ 7) : Five B ∨ (B.card = 7 ∧ ∑ x ∈ B, x = 0) := by
  have h (u : Form V) (hu : u ≠ 0) : ∃ x ∈ B, u x = 0 :=
    hh (LinearMap.ker u) (by have := dimKer hu; omega)
  obtain ⟨S,hs,hz,ho⟩ := oddSet B (by
    intro u
    by_cases hu : u = 0
    · obtain ⟨v,hv⟩ := formExists (show 0 < finrank K V by omega)
      obtain ⟨x,hx,_⟩ := h v hv
      exact ⟨x,hx,by simp [hu]⟩
    exact h u hu)
  have hl := card_le_card hs
  have H : S.card = 1 ∨ S.card = 3 ∨ S.card = 5 ∨ S.card = 7 := by omega
  rcases H with l|l|l|l
  · obtain ⟨x,rfl⟩ := card_eq_one.mp l
    simp at hz
    exact (hb.nz (hz ▸ hs (mem_singleton_self x))).elim
  · obtain ⟨x,y,z,a,b,c,rfl⟩ := card_eq_three.mp l
    simp [a,b,c] at hz
    rw [← add_assoc, sum_zero] at hz
    exact (hb x (hs (by simp)) y (hs (by simp)) (by rw [hz]; apply hs; simp)).elim
  · exact .inl ⟨S,hs,l,hz⟩
  · have := eq_of_subset_of_card_le hs (by omega)
    exact .inr (this ▸ And.intro l hz)

end R25

#print axioms R25.mem_out
#print axioms R25.separate
#print axioms R25.splitSum
#print axioms R25.splitCard
#print axioms R25.weightedBound
#print axioms R25.prodChi
#print axioms R25.oddSet
#print axioms R25.circuit
