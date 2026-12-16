import NLA.MF01.Rows
import Mathlib.RingTheory.Polynomial.ScaleRoots
import Mathlib.Algebra.Polynomial.Lifts

/-! The six high rows over a commutative ring. Both the fourth-power
    obstruction and the two quotient rows are retained under specialization. -/

open Polynomial

namespace MF01

structure Six {K : Type*} [CommRing K] (P S B L E : K[X]) : Prop where
  degP : P.natDegree ≤ 32
  topP : P.coeff 32 = 1
  degS : S.natDegree ≤ 16
  topS : S.coeff 16 = 1
  degB : B.natDegree ≤ 8
  topB : B.coeff 8 = 1
  degG : (S^2-P).natDegree ≤ 12
  degJ : (B^2-S).natDegree ≤ 6
  quotient : S^2-P = B*L+E
  degL : L.natDegree ≤ 4
  zeroL : L.coeff 0 = 0
  skewL : 2*L.coeff 3 = B.coeff 7 * L.coeff 4
  degE : E.natDegree ≤ 8
  skewE : E.coeff 7 = B.coeff 7 * E.coeff 8

lemma Rows.six {P S B L E : ℝ[X]} {w : ℝ} (h : Rows P S B L E w) :
    Six P S B L E := by
  refine ⟨h.degreeP.le,monic_coeff_at h.monicP h.degreeP,h.degreeS.le,
    monic_coeff_at h.monicS h.degreeS,h.degreeB.le,monic_coeff_at h.monicB h.degreeB,
    h.boundG,h.boundJ,h.quotient,h.lowL.1,h.zeroL,?_,h.boundE,h.seventhE⟩
  rw [h.lowL.2]
  ring

namespace Six

variable {K F : Type*} [CommRing K] [CommRing F] {P S B L E : K[X]}

lemma map (h : Six P S B L E) (f : K →+* F) :
    Six (P.map f) (S.map f) (B.map f) (L.map f) (E.map f) := by
  refine ⟨natDegree_map_le.trans h.degP,by rw [coeff_map,h.topP,map_one],
    natDegree_map_le.trans h.degS,by rw [coeff_map,h.topS,map_one],
    natDegree_map_le.trans h.degB,by rw [coeff_map,h.topB,map_one],
    ?_,?_,?_,natDegree_map_le.trans h.degL,by rw [coeff_map,h.zeroL,map_zero],
    ?_,natDegree_map_le.trans h.degE,?_⟩
  · rw [← Polynomial.map_pow,← Polynomial.map_sub]
    exact natDegree_map_le.trans h.degG
  · rw [← Polynomial.map_pow,← Polynomial.map_sub]
    exact natDegree_map_le.trans h.degJ
  · rw [← Polynomial.map_pow,← Polynomial.map_sub,h.quotient,
      Polynomial.map_add,Polynomial.map_mul]
  · rw [coeff_map,coeff_map,coeff_map,← map_mul,← h.skewL,map_mul,map_ofNat]
  · rw [coeff_map,coeff_map,coeff_map,h.skewE,map_mul]

lemma of_injective (f : K →+* F) (hf : Function.Injective f)
    (h : Six (P.map f) (S.map f) (B.map f) (L.map f) (E.map f)) :
    Six P S B L E := by
  have hG := h.degG
  have hJ := h.degJ
  rw [← Polynomial.map_pow,← Polynomial.map_sub,natDegree_map_eq_of_injective hf] at hG hJ
  refine ⟨by simpa only [natDegree_map_eq_of_injective hf] using h.degP,?_,
    by simpa only [natDegree_map_eq_of_injective hf] using h.degS,?_,
    by simpa only [natDegree_map_eq_of_injective hf] using h.degB,?_,hG,hJ,?_,
    by simpa only [natDegree_map_eq_of_injective hf] using h.degL,?_,?_,
    by simpa only [natDegree_map_eq_of_injective hf] using h.degE,?_⟩
  · apply hf
    rw [← coeff_map,h.topP,map_one]
  · apply hf
    rw [← coeff_map,h.topS,map_one]
  · apply hf
    rw [← coeff_map,h.topB,map_one]
  · apply Polynomial.map_injective f hf
    rw [Polynomial.map_sub,Polynomial.map_pow,Polynomial.map_add,Polynomial.map_mul,h.quotient]
  · apply hf
    rw [← coeff_map,h.zeroL,map_zero]
  · apply hf
    rw [map_mul,map_ofNat,map_mul,← coeff_map,← coeff_map,← coeff_map,h.skewL]
  · apply hf
    rw [map_mul,← coeff_map,← coeff_map,← coeff_map,h.skewE]

end Six
end MF01
