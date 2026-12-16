import NLA.MF01.ValuationTransfer
import NLA.MF01.Reduction13

/-! Valuation charts attached to the actual remaining systems. -/

open Polynomial

namespace MF01

variable {a b : ℕ} {P S B L E : ℝ[X]} {w y : ℝ}

lemma derivative_factor (h : Rows P S B L E w)
    (ha : (X+1)^a ∣ P+C y) (hb : (X-1)^b ∣ P-C y)
    (ha' : 0 < a) (hb' : 0 < b) :
    ∃ Q : ℝ[X], Q.Monic ∧ Q.natDegree = 33-a-b ∧
    derivative P = C 32 * ((X+1)^(a-1) * (X-1)^(b-1)) * Q := by
  have hdvd : (X+1)^(a-1) * (X-1)^(b-1) ∣ derivative P := by
    apply endpoint_coprime.pow.mul_dvd
    · simpa using pow_sub_one_dvd_derivative_of_pow_dvd ha
    · simpa using pow_sub_one_dvd_derivative_of_pow_dvd hb
  have hm : ((X+1:ℝ[X])^(a-1) * (X-1)^(b-1)).Monic := by
    simpa using ((monic_X_add_C (1:ℝ)).pow (a-1)).mul ((monic_X_sub_C 1).pow (b-1))
  obtain ⟨q,hq⟩ := hdvd
  have hne : derivative P ≠ 0 := derivative_ne_zero.mpr (by rw [h.degreeP]; decide)
  have hnq : q ≠ 0 := by
    intro he
    rw [he,mul_zero] at hq
    exact hne hq
  have hdeg : q.natDegree = 33-a-b := by
    have he := congrArg natDegree hq
    rw [natDegree_derivative,h.degreeP,natDegree_mul hm.ne_zero hnq,endpoint_factor_degree] at he
    omega
  have hl := congrArg leadingCoeff hq
  rw [leadingCoeff_derivative,h.monicP.leadingCoeff,h.degreeP,leadingCoeff_mul,
    hm.leadingCoeff,one_mul,one_mul] at hl
  norm_num at hl
  have hn : (32:ℝ) ≠ 0 := by norm_num
  refine ⟨C (32:ℝ)⁻¹*q,?_,(natDegree_C_mul (inv_ne_zero hn)).trans hdeg,?_⟩
  · rw [Monic,leadingCoeff_mul,leadingCoeff_C,← hl,inv_mul_cancel₀ hn]
  · rw [hq,mul_mul_mul_comm (C 32),← map_mul,mul_inv_cancel₀ hn,map_one,one_mul]

def derivativeWeight {n : ℕ} : Option (Fin n) → ℕ
  | none => 1
  | some i => i.val+1

def derivativeCoord (n : ℕ) (Q : ℝ[X]) : Option (Fin n) → ℝ
  | none => 1
  | some i => Q.coeff (n-1-i.val)

/-- Coordinates are the original endpoint half-distance and the five
    nonleading coefficients in the derivative quotient, with their own weights. -/
lemma candidate9_19_chart (hc : Candidate 9 19) :
    ∃ (P S B L E Q : ℝ[X]) (w y : ℝ), Rows P S B L E w ∧
      y ≠ 0 ∧ (X+1)^9 ∣ P+C y ∧ (X-1)^19 ∣ P-C y ∧
      Q.Monic ∧ Q.natDegree = 5 ∧
      derivative P = C 32 * ((X+1)^8 * (X-1)^18) * Q ∧
      ValuationChart 19 derivativeWeight
        (fun i => algebraMap ℝ AlgClosureReal (derivativeCoord 5 Q i)) := by
  obtain ⟨P,S,B,L,E,w,y,h,hy,ha,hb⟩ := hc
  obtain ⟨Q,hm,hd,he⟩ := derivative_factor h ha hb (by decide) (by decide)
  refine ⟨P,S,B,L,E,Q,w,y,h,hy,ha,hb,hm,hd,he,?_⟩
  apply weighted_real_chart (by decide)
  · intro i
    cases i <;> simp [derivativeWeight]
  · exact ⟨none,one_ne_zero⟩

namespace Hermite13

abbrev Index := Option (Fin 6 ⊕ Bool)

def weight : Index → ℕ
  | none => 1
  | some (.inl i) => i.val+1
  | some (.inr false) => 7
  | some (.inr true) => 19

def coord (M : ℝ[X]) (g : ℝ) : Index → ℝ
  | none => 1
  | some (.inl i) => M.coeff (5-i.val)
  | some (.inr false) => 13*g
  | some (.inr true) => g

/-- Under a scaling c, the final two entries are (13*g)/c^7 and
    g/c^19. This is precisely the chart keeping 13*g' and g'*Z^12
    integral for Z=1/c and g'=g/c^7. No integrality of g' is assumed. -/
lemma candidate_chart (hc : Candidate 13 13) :
    ∃ (M S B L E : ℝ[X]) (g w : ℝ), M.Monic ∧ M.natDegree = 6 ∧ g ≠ 0 ∧
      Rows ((X^2-1)^13*M + C g * H) S B L E w ∧
      ValuationChart 13 weight (fun i => algebraMap ℝ AlgClosureReal (coord M g i)) := by
  obtain ⟨M,S,B,L,E,g,w,hm,hd,hg,h⟩ := candidate13_reduction hc
  refine ⟨M,S,B,L,E,g,w,hm,hd,hg,h,?_⟩
  apply weighted_real_chart (by decide)
  · rintro (_|i|(_|_)) <;> simp [weight]
  · exact ⟨none,one_ne_zero⟩

end Hermite13
end MF01
