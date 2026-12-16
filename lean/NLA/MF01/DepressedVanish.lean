import NLA.MF01.DepressedEven

/-! Read degree 20 on a constant input, and finish both vanishings. -/
open Polynomial
namespace MF01.LastGate.Depressed
variable {F : Type*} [Field F] [CharP F 13]
  {T Y A G : F[X]} {p d lam : F}

lemma Series.constant_gap (h : ContactFlow 1 Y (pair p d) (C 0+G*X)) :
    G.coeff 0=0 := by
  let k := halfLift (1:F[X]) (d-2*p)
  have hs := rootS h
  rw [approxS,one_pow,one_mul,zero_div,map_zero,zero_mul,add_zero] at hs
  have hy : Y=1-C k*X^13 := by
    ext i
    by_cases hi : i<20
    · exact coeff_dvd_sub hs hi
    have hd : (1-C k*X^13).natDegree≤13 :=
      (natDegree_sub_le _ _).trans (max_le (by simp)
        ((natDegree_C_mul_le _ _).trans (natDegree_X_pow _).le))
    rw [coeff_eq_zero_of_natDegree_lt (h.deg.trans_lt (by omega : 16 < i)),
      coeff_eq_zero_of_natDegree_lt (hd.trans_lt (by omega : 13 < i))]
  have hsq : Y^2=1-C (2*k)*X^13+C (k^2)*X^26 := by
    rw [hy,map_mul,map_ofNat,map_pow]
    ring
  have he := h.sqr
  rw [hsq,pair_expansion,mul_one,show (X^19*(C (0:F)+G*X))=G*X^20 by rw [map_zero];ring] at he
  have hz := congrArg (fun q : F[X] => q.coeff 20) he
  simp only [coeff_add,coeff_sub,coeff_one,coeff_C_mul_X_pow] at hz
  simpa [coeff_mul_X_pow'] using hz.symm

lemma Data.constant_gap (h : Data 1 Y A G 0 lam) : G.coeff 0=0 := by
  obtain ⟨p,d,hA,-⟩ := h.ends
  rw [hA] at h
  exact Series.constant_gap h.flow

theorem Data.c_zero_lam (h : Data T Y A G 0 lam) (hg : G.coeff 0≠0)
    (he : T.coeff 5=4*T.coeff 2*T.coeff 3)
    (hf : T.coeff 6= -4*T.coeff 2*T.coeff 4-2*(T.coeff 3)^2-2*(T.coeff 2)^3)
    (hd : T.coeff 3*(3*T.coeff 2*T.coeff 4+3*(T.coeff 3)^2-(T.coeff 2)^3)=0) :
    T.coeff 3=0 ∧ lam=0 := by
  have hc := h.c_zero he hf hd
  refine ⟨hc,?_⟩
  by_contra hn
  rw [hc,mul_zero] at he
  have ht := Series.even_constant h hc he hf hn
  rw [ht] at h
  exact hg h.constant_gap

end MF01.LastGate.Depressed
