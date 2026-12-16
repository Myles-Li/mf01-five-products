import NLA.MF01.TwinsBackward

/-! The two possible right profiles give zero or a thirteenth
power. The sign of the left profile is fixed by the lower error. -/
open Polynomial IsLocalRing
namespace MF01.LastGate.ContactLift.Ends.Twins
open Zoom
variable {F : Type*} [Field F] {P U D : F[X]} {k : ℕ} {j : F}


variable [CharP F 13] {a b c : F}

lemma Read.right_cubic (h : Side 14 P U 0 j) (hr : Read P U (two a b) 0 j) (hj : j≠0) :
    rho P U=0 ∨ ∃ x : F, x≠0 ∧ j=3*x^5 ∧ rho P U=x^13 := by
  have h5 : (P^2).coeff 5=0 := by
    apply mul_left_cancel₀ (two_unit13 (F:=F))
    linear_combination h.right_balance
  rw [h.third_sub (by decide) h5,h.right_fourth,zero_mul,sub_zero,hr.cubic]
  obtain ⟨_,ha,hb⟩ := hr.factors.low_case hj
  rcases hb with rfl|rfl
  · refine .inr ⟨a,ha,?_,?_⟩
    · rw [hr.factors.low];linear_combination -15*a^5*(Outer.thirteen (R:=F))
    simp only [two,quad_coeff]
    norm_num [Finset.sum_range_succ,Nat.choose]
    linear_combination a^13*(Outer.thirteen (R:=F))
  left
  let M : F[X] := 1+C (7*a)*X
  have he : two a (-3*a^2)=M^2 := by
    unfold M two
    have hp := congrArg (C : F →+* F[X]) (Outer.thirteen (R:=F))
    simp only [map_mul,map_neg,map_ofNat,map_pow,map_zero] at hp ⊢
    linear_combination (-C a*X-4*(C a)^2*X^2)*hp
  have hm : M.coeff 0=1 := by simp [M,coeff_one]
  have hn : M.natDegree≤1 := by unfold M;compute_degree
  have hx : X^13∣two a (-3*a^2)^7-M := by
    rw [he,← pow_mul,show 2*7=(13+1:ℕ) by decide,pow_succ M,← sub_one_mul]
    exact dvd_mul_of_dvd_left (unit_thirteen hm) _
  rw [coeff_dvd_sub hx (by decide : 5<13),coeff_dvd_sub hx (by decide : 7<13),
    coeff_eq_zero_of_natDegree_lt (hn.trans_lt (by decide : 1<5)),
    coeff_eq_zero_of_natDegree_lt (hn.trans_lt (by decide : 1<7))]
  ring

lemma Read.left_cubic (h : Side 12 P U 0 (-j)) (h5 : (P^2).coeff 5=0)
    (hr : Read P U (four 0 b c (4*b^2)) 0 (-j)) (hf : Flat 0 b c (4*b^2))
    (hb : b≠0) (hc : c^2=11*b^3) :
    rho P U=2*b^5*c := by
  have hu := coeff_dvd_sub hr.quartic (by decide : 1<5)
  rw [coeff_reflect,revAt_le (by decide : 1≤4),power_first 10
    (by simp [four,two,coeff_one])] at hu
  simp only [four,two,coeff_add,coeff_C_mul_X_pow] at hu
  norm_num [coeff_one,coeff_C_mul_X] at hu
  obtain ⟨ht5,ht7,ht8⟩ := hf.back hb hc
  rw [h.third_sub (by decide) h5,hu,mul_zero,sub_zero,hr.cubic,ht5,ht7,ht8]
  linear_combination 4*b^5*c*(Outer.thirteen (R:=F))

end MF01.LastGate.ContactLift.Ends.Twins
