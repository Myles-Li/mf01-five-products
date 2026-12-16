import NLA.MF01.CrossLiftOrbit

open Polynomial
namespace MF01.LastGate.CrossLift
open Digits13.Form

variable {R : Type*} [CommRing R] {z g f : R} {H A M B : R[X]}

lemma gap_map {T : Type*} [CommRing T] (σ : R →+* T) (z g f : R) (A M : R[X]) :
    (gap z g f A M).map σ=gap (σ z) (σ g) (σ f) (A.map σ) (M.map σ) := by
  simp only [gap,tail,Polynomial.map_add,Polynomial.map_sub,Polynomial.map_mul,
    Polynomial.map_pow,map_X,entire_map,map_C,map_mul σ,map_ofNat σ,map_pow σ]

lemma ThickRows.map {T : Type*} [CommRing T] (h : ThickRows z g f H A M B) (σ : R →+* T) :
    ThickRows (σ z) (σ g) (σ f) (H.map σ) (A.map σ) (M.map σ) (B.map σ) := by
  refine ⟨h.unit.map σ,h.scale.map σ,by rw [← map_pow,h.small,map_zero],
    natDegree_map_le.trans h.degH,by rw [coeff_map,h.topH,map_one],
    natDegree_map_le.trans h.degA,natDegree_map_le.trans h.degM,
    natDegree_map_le.trans h.degB,by rw [coeff_map,h.topB,map_one],?_,?_,?_,?_,?_,?_⟩
  · intro i
    rw [coeff_map,h.high,map_add,map_mul,map_mul,map_ofNat,← coeff_map,← coeff_map,
      Polynomial.map_pow,Polynomial.map_mul]
  · intro i hi
    have he := congrArg σ (h.mid i hi)
    simp only [map_mul σ,map_ofNat σ,map_sub σ,map_add σ,← coeff_map,
      Polynomial.map_pow,Polynomial.map_mul,map_C,map_one σ,entire_map] at he
    exact he
  · intro i hi
    rw [← Polynomial.map_pow,coeff_map,h.root i hi,← coeff_map,Polynomial.map_add,
      Polynomial.map_mul,Polynomial.map_mul,Polynomial.map_pow,map_X,map_C]
  · have he := congrArg σ h.first
    simp only [packet,read,← gap_map,coeff_map,map_mul σ,map_sub σ,map_ofNat σ,map_zero σ]
      at he ⊢
    exact he
  · have he := congrArg σ h.second
    simp only [packet,read,← gap_map,coeff_map,map_mul σ,map_sub σ,map_zero σ]
      at he ⊢
    exact he
  have he := h.terminal
  rw [Prod.mk.injEq] at he
  have h1 := congrArg σ he.1
  have h2 := congrArg σ he.2
  simp only [quad,Prod.mk.injEq,packet,read,← gap_map,coeff_map,map_add σ,map_mul σ,
    map_sub σ,map_ofNat σ,map_zero σ] at h1 h2 ⊢
  exact ⟨h1,h2⟩

variable {F : Type*} [Field F] [CharP F 13] {ρ : R →+* F}
attribute [local instance] prime13

lemma Point.fixed (h : Point ρ z g f H A M B) :
    ∃ n : ℕ, 0<n ∧ iterateFrobenius F 13 n (ρ (H.coeff 1))=ρ (H.coeff 1) ∧
      iterateFrobenius F 13 n (ρ (H.coeff 0))=ρ (H.coeff 0) ∧
      iterateFrobenius F 13 n (ρ z)=ρ z ∧ iterateFrobenius F 13 n (ρ f)=ρ f := by
  obtain ⟨n,hn,hx,hz⟩ := periodic_square h.tests
  let σ := iterateFrobenius F 13 n
  have hc : σ (ρ (H.coeff 0))=ρ (H.coeff 0) := by
    change σ (ρ (H.coeff 1))=_ at hx
    rw [h.line,map_sub,map_neg,map_mul,map_ofNat,map_ofNat,hx]
  refine ⟨n,hn,hx,hc,hz,?_⟩
  have hh := congrArg σ h.ratio
  change σ (ρ (H.coeff 1))=_ at hx
  change σ (ρ z)=_ at hz
  simp only [ev_map,map_mul σ,map_pow σ,map_zero σ,map_ofNat σ,hx,hc,hz] at hh
  have h4 : (4:F)≠0 := by
    rw [show (4:F)=2^2 by norm_num]
    exact pow_ne_zero 2 two_unit13
  have h0 := (h.hc.map ρ).ne_zero
  have hnz := (h.unit.map ρ).ne_zero
  exact mul_left_cancel₀ (mul_ne_zero h4 (pow_ne_zero 13 h0))
    (mul_right_cancel₀ (pow_ne_zero 14 hnz)
      (mul_right_cancel₀ h.tests.second (hh.symm.trans h.ratio)))

end MF01.LastGate.CrossLift
