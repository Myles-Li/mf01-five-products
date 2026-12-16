import NLA.MF01.CrossLiftFrob

open Polynomial
namespace MF01.LastGate.CrossLift
variable {F : Type*} [Field F] [CharP F 13]
  {z f : F} {H A M B P Q : F[X]}
attribute [local instance] prime13

omit [CharP F 13] in
lemma inverse_unique (hc : H.coeff 0≠0) (hp : P.natDegree≤12) (hq : Q.natDegree≤12)
    (he : ∀ i, i<13 → (H*P).coeff i=(H*Q).coeff i) : P=Q := by
  have hz (i : ℕ) (hi : i<13) : (H*(P-Q)).coeff i=0 := by
    rw [mul_sub,coeff_sub,he i hi,sub_self]
  apply sub_eq_zero.mp
  ext i
  rw [coeff_zero]
  induction i using Nat.strong_induction_on with
  | h i ih =>
    by_cases hi : i<13
    · have hh := hz i hi
      rw [mul_comm,Band.conv,Finset.sum_range_succ] at hh
      rw [Finset.sum_eq_zero (fun j hj => by rw [ih j (Finset.mem_range.mp hj),zero_mul]),
        zero_add,Nat.sub_self] at hh
      exact (mul_eq_zero.mp hh).resolve_right hc
    exact coeff_eq_zero_of_natDegree_lt ((natDegree_sub_le _ _).trans_lt
      ((max_le hp hq).trans_lt (by omega : 12 < i)))

lemma octic_unique {S : F[X]} (hp : P.natDegree≤8) (ht : P.coeff 8=1)
    (hq : Q.natDegree≤8) (hu : Q.coeff 8=1)
    (ha : ∀ i, 6 < i → (P^2).coeff i=S.coeff i)
    (hb : ∀ i, 6 < i → (Q^2).coeff i=S.coeff i) : P=Q := by
  have hm : (P+Q).natDegree=8 := natDegree_eq_of_le_of_coeff_ne_zero
    (natDegree_add_le_of_degree_le hp hq)
    (by rw [coeff_add,ht,hu,one_add_one_eq_two];exact two_unit13)
  have hw : (P^2-Q^2).natDegree≤6 := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro i hi
    rw [coeff_sub,ha i hi,hb i hi,sub_self]
  by_contra hn
  rw [sq_sub_sq,natDegree_mul (ne_zero_of_natDegree_gt (by omega : 0<(P+Q).natDegree))
    (sub_ne_zero.mpr hn),hm] at hw
  omega

lemma fixed_all (h : ThickRows z 0 f H A M B) (hc : H.coeff 0≠0)
    (σ : F →+* F) (hh : H.map σ=H) (hz : σ z=z) (hf : σ f=f) :
    A.map σ=A ∧ M.map σ=M ∧ B.map σ=B := by
  have he := h.map σ
  rw [map_zero,hz,hf,hh] at he
  refine ⟨inverse_unique hc he.degA h.degA ?_,?_,
    octic_unique he.degB he.topB h.degB h.topB he.root
      (by simpa only [map_zero,zero_mul,add_zero] using h.root)⟩
  · intro i hi
    exact mul_left_cancel₀ two_unit13 (by rw [h.mid i hi,he.mid i hi,zero_mul,zero_mul])
  ext i
  simp only [h.high,he.high,mul_zero,zero_mul]

variable {R : Type*} [CommRing R] {ρ : R →+* F}

structure Mate (ρ : R →+* F) (σ : R →+* R) (z g f : R) (H A M B : R[X]) : Prop where
  null : σ g=0
  zfix : ρ (σ z)=ρ z
  ffix : ρ (σ f)=ρ f
  Hfix : (H.map σ).map ρ=H.map ρ
  Afix : (A.map σ).map ρ=A.map ρ
  Mfix : (M.map σ).map ρ=M.map ρ
  Bfix : (B.map σ).map ρ=B.map ρ

variable [CharP R 13] {z g f : R} {H A M B : R[X]}

lemma Point.conjugate (h : Point ρ z g f H A M B) :
    ∃ σ : R →+* R, Mate ρ σ z g f H A M B := by
  obtain ⟨n,hn,hx,hc,hz,hf⟩ := h.fixed
  let τ := iterateFrobenius F 13 n
  let σ := iterateFrobenius R 13 n
  have hs : σ g=0 := by
    have hh : 2≤13^n := by
      have hw := Nat.pow_le_pow_right (by decide : 0<13) hn
      exact le_trans (by decide : 2≤13^1) hw
    rw [show σ=_ from rfl,iterateFrobenius_def,← Nat.sub_add_cancel hh,pow_add,h.small,mul_zero]
  have he : ρ.comp σ=τ.comp ρ := by
    ext x
    simp [σ,τ,iterateFrobenius_def]
  have hm : (H.map ρ).map τ=H.map ρ := by
    ext i
    by_cases hi : i≤3
    · interval_cases i <;> simp [coeff_map,h.norm,h.topH,τ,hx,hc]
    rw [coeff_map,coeff_map,coeff_eq_zero_of_natDegree_lt
      (h.degH.trans_lt (by omega : 3 < i)),map_zero,map_zero]
  have hh := h.toThickRows.map ρ
  rw [h.bar] at hh
  obtain ⟨ha,hq,hb⟩ := fixed_all hh (by rw [coeff_map];exact (h.hc.map ρ).ne_zero) τ hm hz hf
  exact ⟨σ,hs,(DFunLike.congr_fun he z).trans hz,(DFunLike.congr_fun he f).trans hf,
    by rw [map_map,he,← map_map,hm],by rw [map_map,he,← map_map,ha],
    by rw [map_map,he,← map_map,hq],by rw [map_map,he,← map_map,hb]⟩

end MF01.LastGate.CrossLift
