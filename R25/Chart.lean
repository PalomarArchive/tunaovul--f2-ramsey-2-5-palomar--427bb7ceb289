module

public import R25.Pieces

@[expose] public section

set_option autoImplicit true
set_option relaxedAutoImplicit true

open Finset Module
namespace R25
open scoped Classical
variable {V : Type} [AddCommGroup V] [Module K V] [Finite V]

def Frame (A : Finset V) : Prop :=
  ∃ j : D →ₗ[K] V, Function.Injective j ∧ ∀ x ∈ letters, j x ∈ A

theorem generated : ∀ x : D, x ≠ 0 → x ∉ letters →
    ∃ i k : Fin 5, i ≠ k ∧ x = q i + q k := by decide +kernel

omit [Finite V] in
theorem toFrame {A : Finset V} (ha : Cap A) (hf : Five A) : Frame A := by
  obtain ⟨Q,hq,h5,hz⟩ := hf
  let e := (equivFinOfCardEq h5).symm
  let v : Fin 5 → V := fun i => e i
  have hs : v 0 + v 1 + v 2 + v 3 = v 4 := by
    have he : ∑ i, v i = 0 :=
      (e.sum_comp fun x => x.val).trans ((sum_coe_sort Q id).trans hz)
    simp only [Fin.sum_univ_succ,Finset.univ_eq_empty, sum_empty,add_zero] at he
    rw [← sum_zero]
    simp only [add_assoc]
    exact he
  let j := linearOfAdd (fun x : D =>
    x.1 • v 0 + x.2.1 • v 1 + x.2.2.1 • v 2 + x.2.2.2 • v 3) (by
      intros
      simp only [Prod.fst_add,Prod.snd_add,add_smul]
      abel)
  have h (i) : j (q i) = v i := by
    fin_cases i <;> simp [j,linearOfAdd,q,hs]
  have m (x) (hx : x ∈ letters) : j x ∈ A := by
    obtain ⟨i,rfl⟩ := (letter_list x).mp hx
    rw [h]; exact hq (e i).2
  refine ⟨j,LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr ?_),m⟩
  intro x hx
  by_contra hn
  obtain ⟨i,k,ne,rfl⟩ := generated x hn (fun r => ha.nz (hx ▸ m x r))
  rw [map_add,h,h,sum_zero] at hx
  exact ne (e.injective (Subtype.ext hx))

omit [Finite V] in
theorem frameInside {A : Finset V} {u : Form V} (hf : Frame (inside A u)) : Frame A := by
  obtain ⟨j,hj,m⟩ := hf
  exact ⟨(LinearMap.ker u).subtype.comp j,fun _ _ e => hj (Subtype.ext e),
    fun x hx => mem_inside.mp (m x hx)⟩

theorem dimD : finrank K D = 4 := by simp [D,finrank_prod]
theorem dimE : finrank K E = 2 := by simp [E,finrank_prod]

variable {W : Type} [AddCommGroup W] [Module K W] [Fintype W]
variable {B C : Finset V}

theorem coordinates (hf : Frame B) (hd : finrank K V = 4 + finrank K W) :
    ∃ j : (D × W) ≃ₗ[K] V, ∀ x ∈ letters, j (x,0) ∈ B := by
  obtain ⟨g,hg,m⟩ := hf
  obtain ⟨P,hp⟩ := g.range.exists_isCompl
  let e := g.range.prodEquivOfIsCompl P hp
  have l := e.finrank_eq
  rw [finrank_prod,LinearMap.finrank_range_of_inj hg, dimD,hd] at l
  let t := LinearEquiv.ofFinrankEq W P (R := K) (by omega)
  refine ⟨((LinearEquiv.ofInjective g hg).prodCongr t).trans e, fun x hx => ?_⟩
  change g x + (t 0).val ∈ B
  simpa using m x hx

noncomputable def slice (j : (D × W) ≃ₗ[K] V) (C : Finset V) (y : W) : Finset D :=
  univ.filter fun x => j (x,y) ∈ C

omit [Finite V] [Fintype W] in
@[simp] theorem mem_slice {j : (D × W) ≃ₗ[K] V} {y : W} {x : D} :
    x ∈ slice j C y ↔ j (x,y) ∈ C := by simp [slice]

theorem sumSlice (j : (D × W) ≃ₗ[K] V) (C : Finset V) :
    ∑ y, (slice j C y).card = C.card := by
  let := Fintype.ofFinite V
  have h := j.toEquiv.sum_comp (fun v => if v ∈ C then 1 else (0:ℕ))
  rw [Fintype.sum_prod_type,sum_comm, ← sum_filter,
      show univ.filter (fun v => v ∈ C) = C by ext; simp] at h
  simp only [← sum_filter,sum_const,nsmul_eq_mul,mul_one,LinearEquiv.coe_toEquiv] at h
  exact h

omit [Finite V] [Fintype W] in
theorem isPiece {j : (D × W) ≃ₗ[K] V} (m : ∀ x ∈ letters, j (x,0) ∈ B)
    (hs : ∀ x ∈ C, ∀ y ∈ C, x+y ∉ B) (y : W) : Piece (slice j C y) := by
  intro x hx z hz h
  apply hs _ (mem_slice.mp hx) _ (mem_slice.mp hz)
  rw [← map_add, Prod.mk_add_mk, twice]
  exact m _ h

theorem eightCosets (hf : Frame B) (hd : finrank K V = 7)
    (hs : ∀ x ∈ C, ∀ y ∈ C, x+y ∉ B) : C.card ≤ 40 := by
  obtain ⟨j,m⟩ := coordinates (W := Vec 3) hf (by simp [Vec,hd])
  rw [← sumSlice j C]
  exact (sum_le_sum (fun y _ => (isPiece m hs y).size)).trans (by
    simp [size (Vec 3),Vec])


def interp (a b c : E) : E →ₗ[K] E :=
  linearOfAdd (fun y : E => y.1 • (a+b) + y.2 • (a+c)) (by
    intros; simp only [Prod.fst_add,Prod.snd_add,add_smul]; abel)

/-- Interpolate the four omitted values by an affine function on E.
Its linear part together with the plane projection defines g. -/
theorem avoid (hf : Frame B) (hd : finrank K V = 6) (hb : B.card = 5)
    (hs : ∀ x ∈ C, ∀ y ∈ C, x+y ∉ B) (hc : C.card < 16) :
    ∃ (g : V →ₗ[K] E) (a : E), Function.Surjective g ∧
      (∀ x ∈ B, g x ≠ 0) ∧ ∀ x ∈ C, g x ≠ a := by
  obtain ⟨j,m⟩ := coordinates (W := E) hf (by rw [hd,dimE])
  have l := sumSlice j C
  have allE : (univ : Finset E) = {(0,0),(1,0),(0,1),(1,1)} := by decide +kernel
  rw [allE] at l
  rw [sum_insert (by decide), sum_insert (by decide), sum_insert (by decide), sum_singleton] at l
  obtain ⟨f,a,b,c,t,ma,mb,mc,mt,e⟩ := fourPiece (isPiece m hs (0,0)) (isPiece m hs (1,0))
    (isPiece m hs (0,1)) (isPiece m hs (1,1)) (by omega)
  let g := ((πD f).coprod (interp a b c)).comp j.symm.toLinearMap
  have eval (x y) : g (j (x,y)) = pr f x + interp a b c y := by
    simp [g,πD,linearOfAdd]
  refine ⟨g,a,?_,?_,?_⟩
  · intro y
    obtain ⟨x,hx⟩ := (prLetter f).2 y
    exact ⟨j (x,0),by rw [eval,map_zero,add_zero,hx]⟩
  · have inj : Function.Injective (fun x : D => j (x,(0:E))) :=
      fun _ _ h => congrArg Prod.fst (j.injective h)
    have sub : letters.image (fun x : D => j (x,(0:E))) ⊆ B :=
      image_subset_iff.mpr m
    have he := eq_of_subset_of_card_le sub (by rw [card_image_of_injective _ inj, lettersCard,hb])
    intro v hv
    rw [← he] at hv
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hv
    rw [eval,map_zero,add_zero]
    exact (prLetter f).1 x hx
  · intro v hv r
    obtain ⟨⟨x,y⟩,rfl⟩ := j.surjective v
    rw [eval] at r
    have k : pr f x = a + interp a b c y := by
      simpa only [add_assoc,twice,add_zero] using congrArg (· + interp a b c y) r
    have my := mem_slice.mpr hv
    have hy := mem_univ y
    rw [allE] at hy
    simp only [mem_insert,mem_singleton] at hy
    rcases hy with rfl|rfl|rfl|rfl
    · apply ma x my; simpa [interp,linearOfAdd] using k
    · apply mb x my; simpa [interp,linearOfAdd] using k
    · apply mc x my; simpa [interp,linearOfAdd] using k
    · apply mt x my
      rw [k,← (sum_zero _ _).mp e]
      simp [interp,linearOfAdd,← add_assoc,add_comm b a]


/-- Extend g across the outer hyperplane, prescribing the constant
term on e. A zero sum of omissions would give a blue kernel of rank 5. -/
theorem fourBound {A : Finset V} {u : Form V} {e : V}
    (hd : finrank K V = 7) (ha : Cap A) (hh : Hits A 5) (he : u e = 1)
    (hf : Frame (inside A u)) (hb : (inside A u).card = 5) : 16 ≤ (outside A u e).card := by
  by_contra! h
  have du := dimKer (f := u) (by rintro rfl; simp at he)
  obtain ⟨g,a,hg,l,r⟩ := avoid hf (by omega) hb (separate ha u e) h
  obtain ⟨v,hv⟩ := g.exists_extend
  let w := v + u.smulRight (v e + a)
  have w0 (x : LinearMap.ker u) : w x.val = g x := by
    change v x.val + u x.val • (v e + a) = g x
    rw [show u x.val = 0 from x.property,zero_smul,add_zero,← hv]
    rfl
  have we : w e = a := by
    change v e + u e • (v e + a) = a
    rw [he,one_smul,cancel]
  have sur : Function.Surjective w := by
    intro y
    obtain ⟨x,rfl⟩ := hg y
    exact ⟨_,w0 x⟩
  have dim := w.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr sur,finrank_top,dimE] at dim
  obtain ⟨x,hx,hk⟩ := hh (LinearMap.ker w) (by omega)
  change w x = 0 at hk
  rcases bit (u x) with h0 | h1
  · exact l ⟨x,h0⟩ (mem_inside.mpr hx) ((w0 ⟨x,h0⟩).symm.trans hk)
  · let y : LinearMap.ker u := ⟨e+x,by rw [LinearMap.mem_ker,map_add,he,h1]; decide⟩
    apply r y (mem_out.mpr (by change e+(e+x) ∈ A; simpa))
    rw [← w0]
    change w (e+x) = a
    rw [map_add,we,hk,add_zero]

end R25

#print axioms R25.generated
#print axioms R25.toFrame
#print axioms R25.frameInside
#print axioms R25.dimD
#print axioms R25.dimE
#print axioms R25.coordinates
#print axioms R25.mem_slice
#print axioms R25.sumSlice
#print axioms R25.isPiece
#print axioms R25.eightCosets
#print axioms R25.avoid
#print axioms R25.fourBound
