import NLA.MF01.TripleLocated

/-! The lower projected column is fixed up to a nonzero scalar. -/
open Polynomial IsLocalRing
namespace MF01.LastGate.ContactLift.Ends.Triple
variable {F : Type*} [Field F]

noncomputable def patternD (F : Type*) [Field F] : F[X] :=
  (X-1)^4 + C 6*(X-1)^3 + (X-1)^2 + C 4*(X-1) + C 3

noncomputable def patternJ (F : Type*) [Field F] : F[X] :=
  X^3*(11*X^3+2*X^2+2*X+1)

lemma patternD_read (i : ℕ) (hi : i<5) :
    (taylor 1 (patternD F)).coeff i=(![3,4,1,6,1] : Fin 5 → F) ⟨i,hi⟩ := by
  simp only [patternD,map_add,taylor_pow,map_sub,taylor_X,taylor_one,map_one,add_sub_cancel_right,
    taylor_mul,taylor_C,coeff_add,coeff_C_mul]
  interval_cases i <;> simp [coeff_X_pow,coeff_X,coeff_C]

lemma patternJ_fit [CharP F 13] :
    (X-1)^5∣patternJ F-X^6*patternD F := by
  refine ⟨-X^3*((X-1)^2+9*(X-1)+22),?_⟩
  have he : (13:F[X])=0 := by rw [← map_ofNat (C : F →+* F[X]),Outer.thirteen,map_zero]
  rw [patternD,patternJ,map_ofNat,map_ofNat,map_ofNat]
  linear_combination X^3*(-2*(X-1)^4-(X-1)^3+(X-1)^2+2*(X-1)+1)*he

lemma patternJ_unique [CharP F 13] {J : F[X]} {v : F}
    (hx : X^3∣J) (hn : J.natDegree≤6)
    (hy : (X-1)^5∣J-X^6*(C v*patternD F)) : J=C v*patternJ F := by
  apply Outer.agree ((monic_X.pow 3).mul ((y_monic F).pow 5)) _ hn
  · exact (natDegree_C_mul_le _ _).trans (by unfold patternJ;compute_degree)
  · apply coprime01.pow.mul_dvd
    · exact dvd_sub hx (dvd_mul_of_dvd_right (dvd_mul_right _ _) _)
    convert dvd_sub hy (dvd_mul_of_dvd_right patternJ_fit (C v)) using 1
    ring
  rw [natDegree_mul (pow_ne_zero _ X_ne_zero) (pow_ne_zero _ one_ne_X),natDegree_X_pow,
    natDegree_pow,show (X-1:F[X]).natDegree=1 by simpa using natDegree_X_sub_C (1:F)]
  decide

variable {V : ValuationSubring AlgClosureReal} {c : IntegralUnit V 12 14}
variable {f : Frame c} {g : Block f} {r : Roots g} {z : Chart r} {h : Layer z}
local notation "π" => residue V


variable [CharP (ResidueField V) 13] {hh : Terminal z h} {x : Jet V} {s : V}

theorem Located.column (m : Located hh x s) :
    ∃ n : V, f.b=s^30*x.l^6*n ∧
      C (π n)*r.D.map π=C ((π x.l)^4*z.e^2)*patternD (ResidueField V) ∧
      C (π n)*f.J.map π=C ((π x.l)^4*z.e^2)*patternJ (ResidueField V) := by
  obtain ⟨n,hn,he⟩ := m.toPlaced.factor
  have hD : C (π n)*r.D.map π=C ((π x.l)^4*z.e^2)*patternD (ResidueField V) := by
    have eq : taylor 1 (C (π n)*r.D.map π)=
        taylor 1 (C ((π x.l)^4*z.e^2)*patternD (ResidueField V)) := by
      rw [taylor_mul,taylor_C,taylor_mul,taylor_C]
      ext i
      rw [coeff_C_mul,coeff_C_mul]
      by_cases hi : i<5
      · rw [patternD_read _ hi,← m.lower i hi,← he i hi,map_mul,atOne,← coeff_map,
          map_taylor,map_one]
      have hv : (patternD (ResidueField V)).natDegree≤4 := by unfold patternD;compute_degree
      rw [coeff_eq_zero_of_natDegree_lt (by rw [natDegree_taylor]
                                            exact natDegree_map_le.trans_lt
                                              (r.degD.trans_le (le_of_not_gt hi))),
        coeff_eq_zero_of_natDegree_lt (by rw [natDegree_taylor];exact hv.trans_lt (by omega)),
        mul_zero,mul_zero]
    have ht := congrArg (taylor (-1:ResidueField V)) eq
    rwa [taylor_taylor,taylor_taylor,neg_add_cancel,taylor_zero,taylor_zero] at ht
  refine ⟨n,hn,hD,patternJ_unique (dvd_mul_of_dvd_right f.leftJ _)
    ((natDegree_C_mul_le _ _).trans f.boundJ) ?_⟩
  rw [← hD]
  convert dvd_mul_of_dvd_right r.low (C (π n)) using 1
  ring

end MF01.LastGate.ContactLift.Ends.Triple
