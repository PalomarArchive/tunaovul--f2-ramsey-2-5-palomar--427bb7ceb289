module

public import R25.Weights
public import R25.Chart

@[expose] public section

set_option autoImplicit true
set_option relaxedAutoImplicit true

open Finset Module
namespace R25
open scoped Classical
variable {V : Type} [AddCommGroup V] [Module K V] [Finite V]

variable {A : Finset V}

theorem positive {V : Type} [AddCommGroup V] [Module K V] [Finite V] {A : Finset V}
    (hh : Hits A 5) (hd : 5 ≤ finrank K V) : 0 < A.card := by
  by_cases h : finrank K V = 5
  · obtain ⟨x,hx,_⟩ := hh ⊤ (by rwa [finrank_top])
    exact card_pos.mpr ⟨x,hx⟩
  obtain ⟨u,hu⟩ := formExists (show 0 < finrank K V by omega)
  have du := dimKer hu
  have p := positive (hh.ins u) (by omega)
  rw [card_inside] at p
  exact lt_of_lt_of_le p (card_le_card (filter_subset _ _))
termination_by finrank K V

/-- Only the equality information needed in dimension eight is retained.
A cap meeting every five-space with at most 21 points has exactly 21
and contains a five-point circuit. -/
theorem boundSeven (hd : finrank K V = 7) (ha : Cap A) (hh : Hits A 5)
    (small : A.card ≤ 21) : 21 ≤ A.card ∧ Frame A := by
  obtain ⟨u,hm⟩ := minimum A (by omega)
  obtain ⟨e,he⟩ := LinearMap.surjective_iff_ne_zero.mpr hm.1 1
  have du : finrank K (LinearMap.ker u) = 6 := by have := dimKer hm.1; omega
  have k := splitCard he A
  have sb := sectionBound ha (positive hh (by omega)) hm
  rw [card_forms,hd] at sb
  norm_num at sb
  rw [← card_inside] at sb
  have up : (inside A u).card ≤ 8 := by
    by_contra! h
    have a : (A.card : ℤ) ≤ 21 := by omega
    have b : (9:ℤ) ≤ (inside A u).card := by omega
    nlinarith only [sb,mul_nonneg (sub_nonneg.mpr b)
      (show 0 ≤ 128 - (A.card : ℤ) by omega),sq_nonneg ((A.card : ℤ) - 21),a]
  have hb := ha.ins u
  have ht := hh.ins u
  have hs := separate ha u e
  have hl := weightedBound he hm
  by_cases b8 : (inside A u).card = 8
  · exact (noEight hb du hs hl b8 (by omega)).elim
  by_cases b7 : (inside A u).card = 7
  · exact (noSeven hb du ht hs hl b7 (by omega)).elim
  have hf := (circuit hb ht du (by omega)).resolve_right (fun h => b7 h.1)
  have fr := toFrame hb hf
  refine ⟨?_,frameInside fr⟩
  have low : 5 ≤ (inside A u).card := by
    obtain ⟨Q,hq,h5,_⟩ := hf
    exact h5 ▸ card_le_card hq
  by_cases b5 : (inside A u).card = 5
  · have := fourBound hd ha hh he fr b5
    omega
  by_contra! h
  exact noSix hb du hs hl (by omega) (by omega) hf

theorem boundEight (hd : finrank K V = 8) (ha : Cap A) (hh : Hits A 5) : False := by
  obtain ⟨u,hm⟩ := minimum A (by omega)
  have du : finrank K (LinearMap.ker u) = 7 := by have := dimKer hm.1; omega
  have sb := sectionBound ha (positive hh (by omega)) hm
  rw [card_forms,hd] at sb
  norm_num at sb
  rw [← card_inside] at sb
  have l : (A.card : ℤ) ≤ 256 := by
    let := Fintype.ofFinite V
    have := card_le_univ A
    rw [size V,hd] at this
    omega
  have up : (inside A u).card ≤ 21 := by
    by_contra! h
    have b : (22:ℤ) ≤ (inside A u).card := by omega
    nlinarith only [sb,mul_nonneg (sub_nonneg.mpr b) (sub_nonneg.mpr l),
      sq_nonneg ((A.card : ℤ) - 75)]
  obtain ⟨b,hf⟩ := boundSeven du (ha.ins u) (hh.ins u) up
  obtain ⟨e,he⟩ := LinearMap.surjective_iff_ne_zero.mpr hm.1 1
  have t := eightCosets hf du (separate ha u e)
  have k := splitCard he A
  have m : (A.card : ℤ) ≤ 61 := by omega
  rw [show (inside A u).card = 21 by omega] at sb
  norm_num at sb
  nlinarith only [sb,m,sq_nonneg ((A.card : ℤ) - 61)]

def RedPlane (A : Finset V) : Prop :=
  ∃ U : Submodule K V, finrank K U = 2 ∧ ∀ x ∈ U, x ≠ 0 → x ∈ A

omit [Finite V] in
theorem red_of_not_cap (hn : 0 ∉ A) (h : ¬Cap A) : RedPlane A := by
  unfold Cap at h
  push Not at h
  obtain ⟨x,hx,y,hy,hz⟩ := h
  let j := linearOfAdd (fun z : E => z.1 • x + z.2 • y) (by
    intros; simp only [Prod.fst_add,Prod.snd_add,add_smul]; abel)
  have red (z : E) (h : z ≠ 0) : j z ∈ A := by
    obtain ⟨a,b⟩ := z
    rcases bit a with rfl|rfl <;> rcases bit b with rfl|rfl
    · exact (h rfl).elim
    all_goals simp [j,linearOfAdd,hx,hy,hz]
  have inj : Function.Injective j := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro z hz'
    by_contra hne
    exact hn (hz' ▸ red z hne)
  refine ⟨j.range,(LinearMap.finrank_range_of_inj inj).trans dimE,?_⟩
  rintro _ ⟨z,rfl⟩ hne
  exact red _ (by rintro rfl; simp at hne)

theorem Cap.noRed (ha : Cap A) : ¬ RedPlane A := by
  rintro ⟨U,hu,h⟩
  let j := LinearEquiv.ofFinrankEq E U (dimE.trans hu.symm)
  have m (x : E) (hx : x ≠ 0) : (j x).val ∈ A :=
    h _ (j x).property (fun he => hx (j.injective (by rw [map_zero]; exact Subtype.ext he)))
  apply ha _ (m (1,0) (by decide)) _ (m (0,1) (by decide))
  change ((j (1,0) + j (0,1)) : U).val ∈ A
  rw [← map_add]
  exact m _ (by decide)

theorem upper : Ramsey 8 := by
  intro A hn
  by_cases h : Cap A
  · right
    by_contra! bad
    exact boundEight (V := Vec 8) (by simp [Vec]) h (fun U hu => by
      obtain ⟨x,hx,hy⟩ := bad U hu
      exact ⟨x,hy,hx⟩)
  · exact .inl (red_of_not_cap hn h)

end R25

#print axioms R25.positive
#print axioms R25.boundSeven
#print axioms R25.boundEight
#print axioms R25.red_of_not_cap
#print axioms R25.Cap.noRed
#print axioms R25.upper
