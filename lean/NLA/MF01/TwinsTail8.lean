import NLA.MF01.TwinsUnequal

/-! Reconstruct the right octic from its two free coefficients in integral
coordinates. Only two must be invertible. -/
open Polynomial IsLocalRing
namespace MF01.LastGate.ContactLift.Ends.Twins
open Zoom
variable {R : Type*} [CommRing R]

variable {P W : R[X]} {u v : R}


noncomputable def tail8 (u v : R) := pack 9 (fun i => match i with
  | 8 => 1
  | 7 => 4*u
  | 6 => 2*v
  | 5 => -8*u*v
  | 4 => 32*u^2*v-2*v^2
  | 3 => -128*u^3*v+24*u*v^2
  | 2 => 512*u^4*v-192*u^2*v^2+4*v^3
  | 1 => -2048*u^5*v+1280*u^3*v^2-80*u*v^3
  | _ => 8192*u^6*v-7680*u^4*v^2+960*u^2*v^3-10*v^4)

set_option maxHeartbeats 900000 in
lemma tail8_vanish (u v : R) (i : ℕ) (hi : 8 ≤ i) (hk : i<14) :
    (tail8 u v^2).coeff i=0 := by
  rw [sq,conv_n]
  interval_cases i <;> norm_num [Finset.sum_range_succ,tail8,coeff_pack] <;> ring

variable [IsDomain R]

lemma tail8_unique (h2 : (2:R)≠0) (hd : P.natDegree≤8) (ht : P.coeff 8=1)
    (hu : P.coeff 7=4*u) (hv : P.coeff 6=2*v)
    (hz : ∀ i, 8 ≤ i → i<14 → (P^2).coeff i=0) : P=tail8 u v := by
  have hn : (tail8 u v).natDegree≤8 := pack_deg _
  have hh : (tail8 u v).coeff 8=1 := by norm_num [tail8,coeff_pack]
  apply unique_part h2 (monic_of_natDegree_le_of_coeff_eq_one 8 hd ht)
    (natDegree_eq_of_le_of_coeff_ne_zero hd (ht.trans_ne one_ne_zero))
    (monic_of_natDegree_le_of_coeff_eq_one 8 hn hh)
    (natDegree_eq_of_le_of_coeff_ne_zero hn (hh.trans_ne one_ne_zero))
  apply lt_of_le_of_lt _ (by decide : 7<8)
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  rw [coeff_sub]
  by_cases h : i<14
  · rw [hz i hi h,tail8_vanish _ _ i hi h,sub_self]
  have hd' : (P^2).natDegree≤16 := by rw [natDegree_pow];omega
  have hn' : (tail8 u v^2).natDegree≤16 := by rw [natDegree_pow];omega
  by_cases hh' : 16 < i
  · rw [coeff_eq_zero_of_natDegree_lt (hd'.trans_lt hh'),
      coeff_eq_zero_of_natDegree_lt (hn'.trans_lt hh'),sub_self]
  have hx (j : ℕ) (hj : 8 < j) := coeff_eq_zero_of_natDegree_lt (hd.trans_lt hj)
  have hy (j : ℕ) (hj : 8 < j) := coeff_eq_zero_of_natDegree_lt (hn.trans_lt hj)
  have he (j : ℕ) (hj : 6 ≤ j) : P.coeff j=(tail8 u v).coeff j := by
    by_cases he : 8 < j
    · rw [hx j he,hy j he]
    interval_cases j <;> norm_num [hu,hv,ht,tail8,coeff_pack]
  rw [sq,sq,conv_n,conv_n,sub_eq_zero]
  apply Finset.sum_congr rfl
  intro j hj
  rw [Finset.mem_range] at hj
  by_cases h1 : 8 < j
  · rw [hx j h1,hy j h1,zero_mul,zero_mul]
  by_cases h3 : 8 < i-j
  · rw [hx _ h3,hy _ h3,mul_zero,mul_zero]
  rw [he _ (by omega),he (i-j) (by omega)]

end MF01.LastGate.ContactLift.Ends.Twins
