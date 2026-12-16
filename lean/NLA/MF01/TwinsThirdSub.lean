import NLA.MF01.TwinsDepth

/-! Compute the local cubic by just four coefficients of the
reversed input. This uses the separate balance at each end. -/
open Polynomial IsLocalRing
namespace MF01.LastGate.ContactLift.Ends.Twins
open Zoom
variable {F : Type*} [Field F] {P U D : F[X]} {k : ℕ} {j : F}


lemma Side.third_sub (h : Side k P U 0 j) (hk : 7<k) (h5 : (P^2).coeff 5=0) :
    rho P U=(P^2).coeff 3-(P^2).coeff 4*U.coeff 3 := by
  have hu := monic_of_natDegree_le_of_coeff_eq_one 4 h.degU h.topU
  have hn := natDegree_eq_of_le_of_coeff_ne_zero h.degU (h.topU.trans_ne one_ne_zero)
  have hne : U≠1 := by intro he;rw [he,natDegree_one] at hn;contradiction
  let M := short P-C ((P^2).coeff 4)*U
  have hd : M.natDegree≤3 := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro i hi
    unfold M
    rw [coeff_sub,short,coeff_pack,coeff_C_mul]
    by_cases h4 : i=4
    · rw [h4,if_pos (by decide),h.topU,mul_one,sub_self]
    rw [coeff_eq_zero_of_natDegree_lt (by omega : U.natDegree < i),mul_zero,sub_zero]
    split
    · interval_cases i
      · contradiction
      · exact h5
      · exact h.sixth
      exact h.vanish _ le_rfl hk
    rfl
  have he : short P%ₘU=M := by
    apply Outer.agree (n:=3) hu (by omega) _ hd
    · unfold M
      rw [modByMonic_eq_sub_mul_div]
      exact ⟨C ((P^2).coeff 4)-short P/ₘU,by ring⟩
    have hx := natDegree_modByMonic_lt (short P) hu hne
    omega
  rw [rho,he]
  unfold M
  rw [coeff_sub,coeff_C_mul,short,coeff_pack,if_pos (by decide)]

lemma Read.cubic (hr : Read P U D 0 j) :
    (P^2).coeff 3=2*((D^7).coeff 5*(D^7).coeff 8+(D^7).coeff 6*(D^7).coeff 7) := by
  have hh (n : ℕ) (hn : n≤8) : P.coeff (8-n)=(D^7).coeff n := by
    rw [← coeff_dvd_sub hr.octic (by omega : n<10),coeff_reflect,revAt_le hn]
  have h0 := hh 8 le_rfl
  have h1 := hh 7 (by decide)
  have h2 := hh 6 (by decide)
  have h3 := hh 5 (by decide)
  norm_num at h0 h1 h2 h3
  rw [sq,coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun j k => P.coeff j*P.coeff k)]
  norm_num [Finset.sum_range_succ,h0,h1,h2,h3]
  ring

end MF01.LastGate.ContactLift.Ends.Twins
