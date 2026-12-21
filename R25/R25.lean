module

public import R25.Upper
public import R25.Certificate

@[expose] public section

set_option autoImplicit true
set_option relaxedAutoImplicit true

open Module Finset
namespace R25

theorem normal (u : Form (Vec 7)) : ∃ n, ∀ x, u x = dot7 (bits n) x := by
  obtain ⟨n,hn⟩ := bitsSurj (fun i => u (Pi.basisFun K (Fin 7) i))
  refine ⟨n, fun x => ?_⟩
  have h := congrArg u ((Pi.basisFun K (Fin 7)).sum_repr x)
  rw [map_sum] at h
  rw [← h,hn]
  simp only [map_smul,Pi.basisFun_repr,smul_eq_mul,mul_comm (x _),Fin.sum_univ_succ,
    univ_eq_empty,sum_empty,add_zero,dot7,add_assoc]
  rfl

/-- The second functional cannot take the value one on an odd zero sum
of points in the kernel of u. -/
theorem certPair (u v : Form (Vec 7)) : ∃ x ∈ certificate, u x = 0 ∧ v x = 0 := by
  obtain ⟨n,hn⟩ := normal u
  have h := rowCheck n
  obtain ⟨a,b,c,d,e,r⟩ : ∃ a b c d e, row n = (a,b,c,d,e) := by
    obtain ⟨a,b,c,d,e⟩ := row n
    exact ⟨_,_,_,_,_,rfl⟩
  rw [r] at h
  obtain ⟨ha,hb,hc,hd,he,hz⟩ := h
  by_contra! bad
  have k (w : Word) (hw : Good n w) : v (bits w) = 1 :=
    (bit _).resolve_left (bad (bits w) (mem_image_of_mem bits hw.1) ((hn _).trans hw.2))
  have eq : bits a + bits b + bits c + bits d + bits e = 0 := funext hz
  have p := congrArg v eq
  rw [map_add,map_add,map_add,map_add,k _ ha,k _ hb,k _ hc,k _ hd,k _ he,map_zero] at p
  exact (by decide : (1:K)+1+1+1+1 ≠ 0) p

theorem certHits : Hits certificate 5 := by
  intro U hu
  have d := U.finrank_quotient_add_finrank
  rw [hu,show finrank K (Vec 7) = 7 by simp [Vec]] at d
  let j := LinearEquiv.ofFinrankEq (Vec 7 ⧸ U) E (R := K) (by rw [dimE]; omega)
  let g := j.toLinearMap.comp U.mkQ
  obtain ⟨x,hx,h1,h2⟩ := certPair ((LinearMap.fst K K K).comp g) ((LinearMap.snd K K K).comp g)
  have h : j (U.mkQ x) = 0 := Prod.ext h1 h2
  exact ⟨x,hx,(Submodule.Quotient.mk_eq_zero U).mp (j.map_eq_zero_iff.mp h)⟩

theorem witness : ∃ A : Finset (Vec 7), A.card = 24 ∧ 0 ∉ A ∧ Cap A ∧
    ¬ RedPlane A ∧ Hits A 5 :=
  ⟨certificate, certCard, certCap.nz, certCap, certCap.noRed, certHits⟩

theorem lower : ¬Ramsey 7 := by
  intro h
  rcases h certificate certCap.nz with red | ⟨U,hu,blue⟩
  · exact certCap.noRed red
  · obtain ⟨x,hx,hU⟩ := certHits U hu
    exact blue x hU hx

/-- Binary Ramsey equality in the adjacent-dimension convention. -/
theorem R₂_2_5 : Ramsey 8 ∧ ¬Ramsey 7 := ⟨upper,lower⟩

end R25

#print axioms R25.normal
#print axioms R25.certPair
#print axioms R25.certHits
#print axioms R25.witness
#print axioms R25.lower
#print axioms R25.R₂_2_5
