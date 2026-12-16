import NLA.MF01.LastLocal

/-! Divide by the monic contact block in the valuation ring. The factors
need only be coprime in the ambient field, even for coincident residues. -/
open Polynomial IsLocalRing
namespace MF01.LastGate

variable {R T : Type*} [CommRing R] [CommRing T]

noncomputable def block (z : R) (a b : ℕ) : R[X] := (X+C z)^a*(X-C z)^b

lemma block_map (φ : R →+* T) (z : R) (a b : ℕ) :
    (block z a b).map φ=block (φ z) a b := by
  simp only [block,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_add,
    Polynomial.map_sub,Polynomial.map_C,Polynomial.map_X]

lemma block_monic (z : R) (a b : ℕ) : (block z a b).Monic :=
  ((monic_X_add_C _).pow _).mul ((monic_X_sub_C _).pow _)

lemma block_deg [IsDomain R] (z : R) (a b : ℕ) : (block z a b).natDegree=a+b := by
  rw [block,((monic_X_add_C z).pow a).natDegree_mul ((monic_X_sub_C z).pow b),
    natDegree_pow,natDegree_pow,natDegree_X_add_C,natDegree_X_sub_C,mul_one,mul_one]

lemma proportional [IsDomain R] {F G : R[X]} {n : ℕ} (hm : G.Monic)
    (hd : G.natDegree=n) (h : F.natDegree≤n) (hv : G∣F) :
    F=G*C (F.coeff n) := by
  by_cases hn : F=0
  · simp [hn]
  obtain ⟨A,rfl⟩ := hv
  have ha := right_ne_zero_of_mul hn
  rw [natDegree_mul hm.ne_zero ha,hd] at h
  have hdA : A.natDegree=0 := by omega
  have he := coeff_mul_degree_add_degree G A
  rw [hd,hdA,add_zero,hm.leadingCoeff,one_mul,leadingCoeff,hdA] at he
  rw [he,← eq_C_of_natDegree_eq_zero hdA]

variable {K : Type*} [Field K] {V : ValuationSubring K}
  {a b : ℕ} (c : LocalData V a b)

namespace LocalData

noncomputable def Q := c.P /ₘ block c.z a b
noncomputable def U := c.P %ₘ block c.z a b

lemma split_output : c.P = c.U + block c.z a b*c.Q :=
  (modByMonic_add_div _ _).symm

lemma degP : c.P.natDegree=32 :=
  natDegree_eq_of_le_of_coeff_ne_zero c.prog.degP (by rw [c.prog.topP];exact one_ne_zero)

lemma degQ : c.Q.natDegree=32-(a+b) := by
  rw [Q,natDegree_divByMonic _ (block_monic _ _ _),block_deg,c.degP]

lemma degU (hn : 0<a+b) : c.U.natDegree<a+b := by
  have h : block c.z a b≠1 := by
    intro e
    have he := block_deg c.z a b
    rw [e,natDegree_one] at he
    omega
  simpa only [U,block_deg] using natDegree_modByMonic_lt c.P (block_monic c.z a b) h

lemma monicQ (hn : 0<a+b) (hm : a+b≤32) : c.Q.Monic := by
  have hq := coeff_mul_degree_add_degree (block c.z a b) c.Q
  rw [block_deg,c.degQ,Nat.add_sub_of_le hm,(block_monic _ _ _).leadingCoeff,one_mul] at hq
  have hp := c.prog.topP
  rw [c.split_output,coeff_add,coeff_eq_zero_of_natDegree_lt
    ((c.degU hn).trans_le hm),zero_add,hq] at hp
  exact hp

lemma rem_left : (X+C c.z)^a∣c.U+C c.t := by
  have h := c.left
  rw [c.split_output,add_right_comm] at h
  exact (dvd_add_left (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)).mp h

lemma rem_right : (X-C c.z)^b∣c.U-C c.t := by
  have h := c.right
  rw [c.split_output,add_sub_right_comm] at h
  exact (dvd_add_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _)).mp h

variable [CharZero K]

lemma derivative_div : block c.z (a-1) (b-1) ∣ derivative c.U := by
  have hz : (c.z:K)≠0 := fun h => c.hz (Subtype.ext h)
  have hc : IsCoprime (X+C (V.subtype c.z)) (X-C (V.subtype c.z)) := by
    have hu : IsUnit (-(V.subtype c.z)-V.subtype c.z) := by
      rw [show -(V.subtype c.z)-V.subtype c.z= -2*(c.z:K) by change -(c.z:K)-c.z=_;ring]
      exact isUnit_iff_ne_zero.mpr (mul_ne_zero (by norm_num) hz)
    simpa only [map_neg,sub_neg_eq_add] using isCoprime_X_sub_C_of_isUnit_sub hu
  have hl := pow_sub_one_dvd_derivative_of_pow_dvd c.rem_left
  have hr := pow_sub_one_dvd_derivative_of_pow_dvd c.rem_right
  rw [map_add,derivative_C,add_zero] at hl
  rw [map_sub,derivative_C,sub_zero] at hr
  apply (Polynomial.map_dvd_map V.subtype Subtype.val_injective (block_monic _ _ _)).mp
  rw [block_map]
  apply hc.pow.mul_dvd
  · simpa only [Polynomial.map_pow,Polynomial.map_add,Polynomial.map_C,Polynomial.map_X]
      using Polynomial.map_dvd V.subtype hl
  · simpa only [Polynomial.map_pow,Polynomial.map_sub,Polynomial.map_C,Polynomial.map_X]
      using Polynomial.map_dvd V.subtype hr

lemma derivative_eq (ha : 1≤a) (hb : 1≤b) :
    derivative c.U=block c.z (a-1) (b-1)*C (c.U.coeff (a+b-1) * ((a+b-1:ℕ):V)) := by
  have h := c.degU (by omega)
  have he := proportional (block_monic _ _ _) (block_deg _ _ _)
    ((natDegree_derivative_le c.U).trans (by omega)) c.derivative_div
  rw [coeff_derivative,← Nat.cast_succ,Nat.succ_eq_add_one,show a-1+(b-1)+1=a+b-1 by omega] at he
  exact he

end LocalData
end MF01.LastGate
