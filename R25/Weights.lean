module

public import R25.Sections

@[expose] public section

set_option autoImplicit true
set_option relaxedAutoImplicit true

open Finset Module
namespace R25
open scoped Classical
variable {V : Type} [AddCommGroup V] [Module K V] [Finite V]

variable {B C Q : Finset V}

omit [Module K V] [Finite V] in
theorem capSub (hb : Cap B) (hs : Q ⊆ B) : Cap Q :=
  fun x hx y hy h => hb x (hs hx) y (hs hy) (hs h)

omit [Finite V] in
theorem specDiff (hs : Q ⊆ B) (u : Form V) :
    |spec B u - spec Q u| ≤ (B.card : ℤ) - Q.card := by
  have t : spec (B \ Q) u + spec Q u = spec B u := sum_sdiff hs
  have l := card_le_card (filter_subset (fun x => u x = 0) (B \ Q))
  rw [spectrum] at t
  unfold cut at t
  rw [card_sdiff_of_subset hs] at t l
  have := card_le_card hs
  rw [abs_le]
  omega

omit [Finite V] in
theorem specParity {S : Finset V} (hs : ∑ x ∈ S, x = 0) (v : Form V) :
    spec S v ≤ S.card ∧ (S.card : ℤ) - spec S v ≥ 0 ∧
      ((S.card : ℤ) - spec S v) % 4 = 0 ∧ -(S.card : ℤ) ≤ spec S v := by
  let T := S.filter (fun x => v x ≠ 0)
  have ht : (S.card : ℤ) - spec S v = 2 * T.card := by
    have l := card_filter_add_card_filter_not (s := S) (fun x => v x = 0)
    rw [spectrum]
    unfold cut T
    simp only [ne_eq] at *
    omega
  have h : (-1:ℤ)^T.card = 1 := by
    have l := prodChi v S
    rw [hs] at l
    have k (x : V) : χ v x = if v x ≠ 0 then -1 else 1 := by simp [χ]
    simp only [k, ← prod_filter, prod_const] at l
    simpa using l
  have hl : T.card % 2 = 0 := by
    by_contra he
    rw [show T.card = 2 * (T.card / 2) + 1 by omega, pow_succ,pow_mul] at h
    norm_num at h
  have : T.card ≤ S.card := card_le_card (filter_subset _ _)
  omega

/-- A common lower bound for c follows from the moments of orders one through three.
If F ≥ -2 then (F+2)(F-3)² is pointwise nonnegative but has negative mean. -/
theorem lowSpec (hb : Cap B) (hd : finrank K V = 6) (l : 6 ≤ B.card) :
    ∃ v : Form V, v ≠ 0 ∧ spec B v ≤ -3 := by
  by_contra! h
  have p : 0 ≤ ∑ v ∈ forms V,
      (spec B v ^ 3 - 4 * spec B v ^ 2 - 3 * spec B v + 18) := by
    apply sum_nonneg
    intro v _
    have hv : -2 ≤ spec B v := by
      by_cases e : v = 0
      · rw [e,spec_zero]; omega
      have := h v e
      omega
    linarith only [mul_nonneg (show 0 ≤ spec B v + 2 by omega) (sq_nonneg (spec B v - 3))]
  rw [sum_add_distrib, sum_sub_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum,
    m3 hb,m2,m1 hb,sum_const,nsmul_eq_mul,card_forms,hd] at p
  norm_num at p
  omega

theorem weightedSum (hd : finrank K V = 6) (hs : ∀ x ∈ C, ∀ y ∈ C, x+y ∉ B) :
    ∑ v ∈ forms V, (1 + spec B v) * spec C v ^ 2 = 64 * (C.card : ℤ) := by
  simp only [add_mul,one_mul,sum_add_distrib,mixed hs,add_zero,m2,card_forms,hd]
  norm_num

theorem bigC (hb : Cap B) (hd : finrank K V = 6) (hl : Bounds B C) (l : 6 ≤ B.card) :
    10 ≤ (C.card : ℤ) := by
  obtain ⟨v,hv,h⟩ := lowSpec hb hd l
  have := hl v hv
  have := abs_nonneg (spec C v)
  have := spectrum B v
  omega

/-- For a five-point circuit, F is -3, 1 or 5. This polynomial equals
32 when F is -3 and vanishes on the others. -/
theorem costSum (hq : Cap Q) (hd : finrank K V = 6) (h5 : Q.card = 5) :
    ∑ v ∈ forms V, (spec Q v ^ 2 - 6 * spec Q v + 5) = 640 := by
  rw [sum_add_distrib,sum_sub_distrib,← mul_sum,m2,m1 hq,sum_const,nsmul_eq_mul,card_forms,hd,h5]
  norm_num

/-- Multiplication by 1 - χ(p) selects the negative sign on the extra
point, doubling its weight. Orthogonality leaves the total unchanged. -/
theorem costExtra (hq : Cap Q) (hd : finrank K V = 6) (h5 : Q.card = 5)
    {p : V} (hp : p ∉ Q) (hb : Cap (insert p Q)) :
    ∑ v ∈ forms V, (spec Q v ^ 2 - 6 * spec Q v + 5) * (1 - χ v p) = 640 := by
  have nz : p ≠ 0 := by rintro rfl; exact hb.nz (by simp)
  have l : ∑ v ∈ forms V, χ v p * spec Q v = 0 := by
    simp only [spec,mul_sum,← chi_add]
    rw [sum_comm]
    apply sum_eq_zero
    intro x hx
    rw [orth, ite_eq_right (by rw [sum_zero]; rintro rfl; contradiction)]
  have t : ∑ v ∈ forms V, χ v p * spec Q v ^ 2 = 0 := by
    apply weighted_zero
    intro x hx y hy e
    exact hb x (by simp [hx]) y (by simp [hy]) (by simp [e])
  rw [← costSum hq hd h5]
  simp only [mul_sub, mul_one,sum_sub_distrib,sub_eq_self]
  simp only [mul_comm _ (χ _ p), mul_add,mul_sub,← mul_assoc, mul_right_comm (χ _ p) 6,
    sum_add_distrib,sum_sub_distrib,← sum_mul,t,l,orth,ite_eq_right nz]
  ring

/-- Isolate the principal term in the weighted second moment. P bounds
the possible negative contributions after scaling by 16. -/
theorem charge (C : Finset V) (W P : Form V → ℤ) (t : ℤ)
    (hs : ∑ v ∈ forms V, W v * spec C v ^ 2 = 64 * (C.card : ℤ))
    (hp : ∑ v ∈ forms V, P v ≤ t) (hz : 0 ≤ P 0)
    (h : ∀ v ≠ 0, 0 ≤ 16 * (W v * spec C v ^ 2) + P v * ((C.card : ℤ) - 10)^2) :
    16 * (W 0 * (C.card : ℤ)^2 - 64 * C.card) ≤ t * ((C.card : ℤ) - 10)^2 := by
  have k : 0 ≤ ∑ v ∈ (forms V).erase 0,
      (16 * (W v * spec C v ^ 2) + P v * ((C.card : ℤ) - 10)^2) :=
    sum_nonneg fun v hv => h v (mem_erase.mp hv).1
  rw [sum_add_distrib,← mul_sum,← sum_mul,sum_erase_eq_sub (mem_forms _),
    sum_erase_eq_sub (mem_forms _),hs,spec_zero] at k
  linarith only [k, mul_le_mul_of_nonneg_right (show ∑ v ∈ forms V, P v - P 0 ≤ t by omega)
    (sq_nonneg ((C.card : ℤ) - 10))]


theorem cheap {w p g c : ℤ} (hw : 0 ≤ w) (hp : 0 ≤ p) :
    0 ≤ 16 * (w * g ^ 2) + p * (c - 10)^2 :=
  add_nonneg (mul_nonneg (by decide) (mul_nonneg hw (sq_nonneg _))) (mul_nonneg hp (sq_nonneg _))

theorem negCost {g c : ℤ} (h : |g| ≤ c - 10) : g^2 ≤ (c-10)^2 := by
  rw [← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) h 2

theorem deepCost {g c : ℤ} (h : |g| ≤ c - 12) (hc : c ≤ 14) : 4*g^2 ≤ (c-10)^2 := by
  have l : |2*g| ≤ c - 10 := by rw [abs_mul]; norm_num; omega
  linarith only [negCost l]

theorem gap {c : ℤ} (l : 10 ≤ c) (u : c ≤ 14) :
    ¬16 * (8 * c^2 - 64 * c) ≤ 640 * (c-10)^2 := by
  intro h
  nlinarith [mul_nonneg (sub_nonneg.mpr l) (sub_nonneg.mpr u)]

theorem noEight (hb : Cap B) (hd : finrank K V = 6)
    (hs : ∀ x ∈ C, ∀ y ∈ C, x+y ∉ B) (hl : Bounds B C)
    (h8 : B.card = 8) (hc : C.card ≤ 13) : False := by
  have l := bigC hb hd hl (by omega)
  have k := charge C (fun v => 1 + spec B v) (fun _ => 16) 1024 (weightedSum hd hs)
    (by simp [card_forms, hd]) (by decide) (by
      intro v hv
      have g := hl v hv
      have := abs_nonneg (spec C v)
      have := spectrum B v
      by_cases w : 0 ≤ 1 + spec B v
      · exact cheap w (by decide)
      have f : spec B v = -2 ∨ spec B v = -4 := by omega
      rcases f with f|f <;> rw [f]
      · linarith only [negCost (show |spec C v| ≤ (C.card : ℤ) - 10 by omega)]
      · linarith only [deepCost (show |spec C v| ≤ (C.card : ℤ) - 12 by omega)
          (by omega), sq_nonneg (spec C v)])
  rw [spec_zero,h8] at k
  norm_num at k
  nlinarith [mul_nonneg (sub_nonneg.mpr l) (sub_nonneg.mpr (show (C.card : ℤ) ≤ 13 by omega))]

theorem noSix (hb : Cap B) (hd : finrank K V = 6)
    (hs : ∀ x ∈ C, ∀ y ∈ C, x+y ∉ B) (hl : Bounds B C)
    (h6 : B.card = 6) (hc : C.card ≤ 14) (hf : Five B) : False := by
  obtain ⟨Q,hq,h5,hz⟩ := hf
  obtain ⟨p,hp⟩ := card_eq_one.mp (show (B \ Q).card = 1 by
    rw [card_sdiff_of_subset hq,h6,h5])
  have ⟨hpb,hpq⟩ := mem_sdiff.mp (show p ∈ B \ Q by simp [hp])
  have e : insert p Q = B := by rw [← singleton_union,← hp,sdiff_union_of_subset hq]
  have w : ∑ v ∈ forms V, (1 + spec B v + χ v p) * spec C v ^ 2 = 64 * (C.card : ℤ) := by
    have t : ∑ v ∈ forms V, χ v p * spec C v ^ 2 = 0 :=
      weighted_zero fun x hx y hy r => hs x hx y hy (r.symm ▸ hpb)
    simp only [add_mul,sum_add_distrib,t,add_zero]
    simpa only [add_mul,sum_add_distrib] using weightedSum hd hs
  have k := charge C (fun v => 1 + spec B v + χ v p)
    (fun v => (spec Q v ^ 2 - 6 * spec Q v + 5) * (1 - χ v p)) 640 w
    (costExtra (capSub hb hq) hd h5 hpq (by rw [e]; exact hb)).le
    (by simp [χ]) (by
      intro v hv
      have g := hl v hv
      have a := specParity hz v
      have b : spec B v = χ v p + spec Q v := by rw [← e]; exact sum_insert hpq
      have x : χ v p = 1 ∨ χ v p = -1 := by unfold χ; split <;> simp
      have f : spec Q v = -3 ∨ spec Q v = 1 ∨ spec Q v = 5 := by omega
      rcases f with f|f|f <;> rcases x with x|x <;> rw [b,x,f]
      all_goals try exact cheap (by decide) (by decide)
      all_goals linarith only [negCost (show |spec C v| ≤ (C.card : ℤ) - 10 by omega)])
  rw [spec_zero, h6, show χ (0 : Form V) p = 1 by simp [χ]] at k
  exact gap (bigC hb hd hl (by omega)) (by omega) (by norm_num at k; exact k)


theorem noSeven (hb : Cap B) (hd : finrank K V = 6) (hh : Hits B 5)
    (hs : ∀ x ∈ C, ∀ y ∈ C, x+y ∉ B) (hl : Bounds B C)
    (h7 : B.card = 7) (hc : C.card ≤ 14) : False := by
  have bad (P : Form V → ℤ) (hp : ∑ v ∈ forms V, P v ≤ 640) (hz : 0 ≤ P 0)
      (h : ∀ v ≠ 0, 0 ≤ 16 * ((1 + spec B v) * spec C v ^ 2) +
        P v * ((C.card : ℤ) - 10)^2) : False := by
    have k := charge C _ P 640 (weightedSum hd hs) hp hz h
    rw [spec_zero,h7] at k
    exact gap (bigC hb hd hl (by omega)) (by omega) (by norm_num at k; exact k)
  rcases circuit hb hh hd (by omega) with ⟨Q,hq,h5,hz⟩ | ⟨_,hz⟩
  · apply bad (fun v => spec Q v ^ 2 - 6 * spec Q v + 5)
      (costSum (capSub hb hq) hd h5).le (by rw [spec_zero,h5]; decide)
    intro v hv
    have a := specParity hz v
    have b := specDiff hq v
    rw [abs_le] at b
    have x := spectrum B v
    have g := hl v hv
    have f : spec Q v = -3 ∨ spec Q v = 1 ∨ spec Q v = 5 := by omega
    have p : 0 ≤ spec Q v ^ 2 - 6 * spec Q v + 5 := by
      rcases f with f|f|f <;> rw [f] <;> decide
    by_cases w : 0 ≤ 1 + spec B v
    · exact cheap w p
    have t : spec Q v = -3 := by omega
    have y : spec B v = -3 ∨ spec B v = -5 := by omega
    rcases y with y|y <;> rw [t,y]
    · linarith only [negCost (show |spec C v| ≤ (C.card : ℤ) - 10 by omega)]
    · linarith only [deepCost (show |spec C v| ≤ (C.card : ℤ) - 12 by omega)
        (by omega),sq_nonneg ((C.card : ℤ) - 10)]
  · apply bad (fun v => (spec B v + 1)^2) _ (sq_nonneg _)
    · intro v hv
      have a := specParity hz v
      have g := hl v hv
      by_cases w : 0 ≤ 1 + spec B v
      · exact cheap w (sq_nonneg _)
      rw [show spec B v = -5 by omega]
      linarith only [deepCost (show |spec C v| ≤ (C.card : ℤ) - 12 by omega) (by omega)]
    · simp only [add_sq, mul_one, one_pow, sum_add_distrib, ← mul_sum, m1 hb, m2,
        sum_const,nsmul_eq_mul,card_forms,hd,h7]
      norm_num

end R25

#print axioms R25.capSub
#print axioms R25.specDiff
#print axioms R25.specParity
#print axioms R25.lowSpec
#print axioms R25.weightedSum
#print axioms R25.bigC
#print axioms R25.costSum
#print axioms R25.costExtra
#print axioms R25.charge
#print axioms R25.cheap
#print axioms R25.negCost
#print axioms R25.deepCost
#print axioms R25.gap
#print axioms R25.noEight
#print axioms R25.noSix
#print axioms R25.noSeven
