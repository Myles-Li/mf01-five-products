import NLA.MF01.TwinsDefectRead

/-! Three leading coefficients of the right octic. The lift of the
quadratic still has a free constant in the valuation ring. -/
open Polynomial IsLocalRing
namespace MF01.LastGate.ContactLift.Ends.Twins
open Zoom


variable {F : Type*} [Field F] [CharP F 13] {P U : F[X]} {j x : F}

omit [CharP F 13] in
lemma Read.linear_top (h : Read P U (two x 0) 0 j) :
    P.coeff 7=7*x ∧ P.coeff 6=21*x^2 ∧ P.coeff 5=35*x^3 := by
  have hh (i : ℕ) (hi : i≤8) : P.coeff (8-i)=(two x 0^7).coeff i := by
    rw [← coeff_dvd_sub h.octic (by omega : i<10),coeff_reflect,revAt_le hi]
  have h1 := hh 1 (by decide)
  have h2 := hh 2 (by decide)
  have h3 := hh 3 (by decide)
  simp only [two,quad_coeff] at h1 h2 h3
  norm_num [Finset.sum_range_succ,Nat.choose] at h1 h2 h3
  refine ⟨?_,?_,?_⟩
  · linear_combination h1
  · linear_combination h2
  linear_combination h3

lemma Read.linear_square (h : Read P U (two x 0) 0 j) (s : Side 14 P U 0 j) :
    (P^2).coeff 15=x ∧ (P^2).coeff 14=0 := by
  obtain ⟨h7,h6,_⟩ := h.linear_top
  have he : (P^2).coeff 14=P.coeff 6*P.coeff 8+P.coeff 7*P.coeff 7+
      P.coeff 8*P.coeff 6 := by
    have hr := congrArg (fun D : F[X] => D.coeff 2)
      (reflect_mul P P s.degP s.degP)
    rw [coeff_reflect,revAt_le (by decide : 2≤8+8),coeff_mul (reflect 8 P) (reflect 8 P),
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun j k => (reflect 8 P).coeff j*(reflect 8 P).coeff k)] at hr
    norm_num [Finset.sum_range_succ,coeff_reflect,revAt_le (by decide : 0≤8),
      revAt_le (by decide : 1≤8),revAt_le (by decide : 2≤8)] at hr
    rw [sq];linear_combination hr
  rw [he,sq,(leading_pair s.degP s.degP).2,h6,h7,s.topP]
  exact ⟨by linear_combination x*(Outer.thirteen (R:=F)),
    by linear_combination 7*x^2*(Outer.thirteen (R:=F))⟩

end MF01.LastGate.ContactLift.Ends.Twins
