import NLA.MF01.CubicScale

/-! The missing fourth-root coefficient without Laurent series.
Multiplying the approximation by X³ clears the negative exponents. -/

open Polynomial IsLocalRing
namespace MF01.Cubic19

open Truncated19 Hermite19

variable {R F : Type*} [CommRing R] [Field F]

def fourthRight (x s : R) :=
  x^5+2*s*x^4-6*s^2*x^3+28*s^3*x^2-154*s^4*x+924*s^5

lemma right_fourth_sq (x s : R) :
    (fourthRight x s)^2-rightRoot x (2*s) =
    19*s^6*(616*x^4-2816*s*x^3+15532*s^2*x^2-92048*s^3*x+569008*s^4) := by
  dsimp [fourthRight,rightRoot]
  ring

noncomputable def front (u v w : R) := froot X (C u) (C v) (C w)
noncomputable def back (s : R) := fourthRight (X-1) (C s)
noncomputable def fourth (u v w s : R) := front u v w * back s

lemma front_eq (u v w : R) : front u v w =
    X^6+C (f1 u v w)*X^5+C (f2 u v w)*X^4+C (f3 u v w)*X^3+
    C (f4 u v w)*X^2+C (f5 u v w)*X+C (f6 u v w) := by
  simp [front,froot,f1,f2,f3,f4,f5,f6,map_ofNat]

lemma fourth_top (u v w s : R) :
    (fourth u v w s).natDegree ≤ 11 ∧ (fourth u v w s).coeff 11 = 1 := by
  have hf : (front u v w).natDegree ≤ 6 := by rw [front_eq];compute_degree!
  have hf' : (front u v w).coeff 6 = 1 := by
    rw [front_eq]
    norm_num [coeff_C_mul_X_pow,coeff_C_mul_X,coeff_C,coeff_X_pow]
  have hb : (back s).natDegree ≤ 5 := by dsimp [back,fourthRight];compute_degree!
  have hcut : (back s - (X-1)^5).natDegree ≤ 4 := by
    rw [show back s-(X-1)^5=2*C s*(X-1)^4-6*C s^2*(X-1)^3+28*C s^3*(X-1)^2-
      154*C s^4*(X-1)+924*C s^5 by dsimp [back,fourthRight];ring]
    compute_degree!
  have hb' := coeff_eq_zero_of_natDegree_lt (hcut.trans_lt (by decide : 4<5))
  have hu : (X-1:R[X]).natDegree ≤ 1 := by compute_degree!
  rw [coeff_sub,sub_eq_zero,show (5:ℕ)=5*1 from rfl,coeff_pow_of_natDegree_le hu] at hb'
  norm_num [coeff_X,coeff_one] at hb'
  refine ⟨natDegree_mul_le_of_le hf hb,?_⟩
  rw [fourth,show (11:ℕ)=6+5 from rfl,coeff_mul_add_eq_of_natDegree_le hf hb,hf',hb',one_mul]

noncomputable def low (u v w s : R) :=
  f4 u v w*(back s).coeff 0+f5 u v w*(back s).coeff 1+f6 u v w*(back s).coeff 2

lemma fourth_low (u v w s : R) : (fourth u v w s).coeff 2 = low u v w s := by
  rw [fourth,coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => (front u v w).coeff i * (back s).coeff j) 2,front_eq]
  norm_num [Finset.sum_range_succ,coeff_C_mul_X_pow,coeff_C_mul_X,coeff_X_pow,coeff_C,coeff_X,low]
  ring

lemma back_residues (π : R →+* F) {s : R} (h : π s=0) :
    π ((back s).coeff 0) = -1 ∧ π ((back s).coeff 1) = 5 ∧ π ((back s).coeff 2) = -10 := by
  have he : (back s).map π = X^5 + C (-5)*X^4+C 10*X^3+C (-10)*X^2+C 5*X+C (-1) := by
    simp [back,fourthRight,h,map_ofNat]
    ring
  rw [← coeff_map,← coeff_map,← coeff_map,he]
  norm_num [coeff_X_pow,coeff_C_mul_X_pow,coeff_C_mul_X,coeff_C,coeff_one]

lemma scaled_front (t x y z : R) :
    C (t^7) ∣ (front (t*x) (t^2*y) (t^3*z))^2-X^6*left (t*x) (t^2*y) (t^3*z) := by
  rw [front,left,fsq]
  simp only [map_mul,map_pow,e7,e8,e9,e10,e11,e12,f1_wt,f2_wt,f3_wt,f4_wt,f5_wt,f6_wt]
  refine ⟨e7 (C x) (C y) (C z)*X^5 +
    C t*e8 (C x) (C y) (C z)*X^4 +
    C t^2*e9 (C x) (C y) (C z)*X^3 +
    C t^3*e10 (C x) (C y) (C z)*X^2 +
    C t^4*e11 (C x) (C y) (C z)*X +
    C t^5*e12 (C x) (C y) (C z),?_⟩
  dsimp [e7,e8,e9,e10,e11,e12]
  ring

lemma scaled_back (s : R) :
    C (19*s^6) ∣ (back s)^2-rightRoot (X-1) (2*C s) := by
  rw [back,right_fourth_sq,map_mul,map_ofNat,map_pow]
  exact dvd_mul_right _ _

lemma dvd_two {Y Z : R[X]} {d : R} (hd : Y.natDegree ≤ 11)
    (hy : IsUnit (Y.coeff 11))
    (h : ∀ i, 13 ≤ i → d ∣ (Y*Z).coeff i) : d ∣ Z.coeff 2 := by
  let l := C (Z.coeff 0) + C (Z.coeff 1)*X
  have hl : l.natDegree ≤ 1 := by dsimp [l];compute_degree!
  have hz : C d ∣ Z-l := by
    apply high_dvd (A:=Y) hd hy
    intro i
    by_cases hi : i < 2
    · right
      have : i=0 ∨ i=1 := by omega
      rcases this with rfl|rfl <;> simp [l,coeff_C]
    left
    rw [mul_sub,coeff_sub,coeff_eq_zero_of_natDegree_lt
      ((natDegree_mul_le_of_le hd hl).trans_lt (by omega : 11+1 < 11+i)),sub_zero]
    exact h _ (by omega)
  have hh := (C_dvd_iff_dvd_coeff _ _).mp hz 2
  rw [coeff_sub,coeff_eq_zero_of_natDegree_lt (hl.trans_lt (by decide : 1<2)),sub_zero] at hh
  exact hh

lemma fourth_divisible {u v w s d : R} {S B : R[X]}
    (hu : IsUnit (2:R)) (hb : B.natDegree ≤ 8) (hbt : B.coeff 8 = 1)
    (hj : (B^2-S).natDegree ≤ 6) (hs : C d ∣ S-approxS u v w s)
    (ha : C d ∣ (front u v w)^2-X^6*left u v w)
    (hc : d ∣ 19*s^6) : d ∣ low u v w s := by
  have hh : C d ∣ (back s)^2-rightRoot (X-1) (2*C s) :=
    (map_dvd C hc).trans (scaled_back s)
  have he : C d ∣ (fourth u v w s)^2-X^6*S := by
    rw [show (fourth u v w s)^2-X^6*S =
      ((front u v w)^2-X^6*left u v w)*(back s)^2 +
      X^6*left u v w*((back s)^2-rightRoot (X-1) (2*C s)) - X^6*(S-approxS u v w s)
      by dsimp [fourth,approxS];ring]
    exact dvd_sub (dvd_add (dvd_mul_of_dvd_left ha _) (dvd_mul_of_dvd_right hh _))
      (dvd_mul_of_dvd_right hs _)
  obtain ⟨hf,hf'⟩ := fourth_top u v w s
  have hx : (X^3*B).natDegree ≤ 11 := natDegree_mul_le_of_le (natDegree_X_pow_le _) hb
  have hx' : (X^3*B).coeff 11 = 1 := by
    rw [show (11:ℕ)=3+8 from rfl,coeff_mul_add_eq_of_natDegree_le (natDegree_X_pow_le _) hb,
      coeff_X_pow_self,hbt,one_mul]
  have hh' : d ∣ (fourth u v w s-X^3*B).coeff 2 := by
    apply dvd_two (Y:=fourth u v w s+X^3*B) (natDegree_add_le_of_degree_le hf hx)
    · rw [coeff_add,hf',hx',one_add_one_eq_two];exact hu
    intro i hi
    rw [show (fourth u v w s+X^3*B)*(fourth u v w s-X^3*B) =
        ((fourth u v w s)^2-X^6*S)-X^6*(B^2-S) by ring,
      coeff_sub,coeff_eq_zero_of_natDegree_lt ((natDegree_mul_le_of_le
        (natDegree_X_pow_le 6) hj).trans_lt (by omega : 6+6 < i)),sub_zero]
    exact (C_dvd_iff_dvd_coeff _ _).mp he i
  rw [coeff_sub,fourth_low,coeff_X_pow_mul',if_neg (by decide),sub_zero] at hh'
  exact hh'

end MF01.Cubic19
