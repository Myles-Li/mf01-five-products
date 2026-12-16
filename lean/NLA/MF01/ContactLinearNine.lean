import NLA.MF01.ContactFamilies

/-! The ninth row on the three remaining linear-factor families.
Removing thirteenth powers never changes coefficient nine. -/
open Polynomial
namespace MF01.LastGate.ContactLift
variable {F : Type*} [Field F] [CharP F 13] {t : F}

omit [CharP F 13] in
lemma reverse_linear {r : Core F 12 14} {k n : ℕ} (h : k+n+2=9)
    (he : r.D=X^k*(X-1)^n*(X+C t)^2) :
    r.top=(1-X)^n*(1+C t*X)^2 := by
  have hm : (X+C t).natDegree≤1 :=
    natDegree_add_le_of_degree_le natDegree_X_le (by simp)
  have hm' : ((X+C t)^2).natDegree≤2 := by rw [natDegree_pow];omega
  have hx := natDegree_X_pow_le (R:=F) k
  have hy := (deg_right (F:=F) n).le
  rw [Core.top,he,← h,reflect_mul _ _ (natDegree_mul_le_of_le hx hy) hm',
    reflect_mul _ _ hx hy,rev_power,rev_right,one_mul]
  have ht : reflect 1 (X+C t)=1+C t*X := by
    rw [reflect_add,reflect_C]
    simp
  rw [sq (X+C t),reflect_mul _ _ hm hm,ht,sq]

lemma reduce_nine {r : Core F 12 14} {n m q : ℕ} (h : 10*n=m+13*q)
    (he : r.top=(1-X)^n*(1+C t*X)^2) :
    ((1-X)^m*(1+C t*X)^7).coeff 9=0 := by
  let H := (1-X)^q*(1+C t*X)
  have hh : H.coeff 0=1 := by simp [H,coeff_zero_eq_eval_zero]
  have hr : r.top^10=(1-X)^m*(1+C t*X)^7*H^13 := by
    rw [he,mul_pow,← pow_mul,← pow_mul,mul_comm n 10,h,pow_add,
      show H=_ from rfl,mul_pow,← pow_mul,mul_comm q 13]
    ring
  have hd : X^13 ∣ r.top^10-(1-X)^m*(1+C t*X)^7 := by
    rw [hr,← mul_sub_one]
    exact dvd_mul_of_dvd_right (unit_thirteen hh) _
  exact (coeff_dvd_sub hd (by decide : 9<13)).symm.trans r.ninth

omit [CharP F 13] in
lemma sum9 (m : ℕ) (t : F) :
    ((1-X)^m*(1+C t*X)^7).coeff 9=
    ∑ i ∈ Finset.range 10,t^i*(Nat.choose 7 i:F)*((-1)^(9-i)*(Nat.choose m (9-i):F)) := by
  have hc (A B : F[X]) : (A*B).coeff 9=
      ∑ i ∈ Finset.range 10, A.coeff i*B.coeff (9-i) := by
    rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => A.coeff i*B.coeff j)]
  rw [mul_comm,show (1-X:F[X])=1+C (-1:F)*X by simp [sub_eq_add_neg],hc]
  simp only [binom_coeff]

lemma left_nine (t : F) :
    ((1-X)^10*(1+C t*X)^7).coeff 9=6*(t^2-2*t+7)*(t+1)^5 := by
  rw [sum9]
  norm_num [Finset.sum_range_succ,Nat.choose]
  linear_combination (-4+9*t^1-222*t^2+540*t^3-690*t^4+336*t^5-66*t^6+3*t^7)*(zero13 (F:=F))

lemma both_nine (t : F) :
    ((1-X)^4*(1+C t*X)^7).coeff 9=6*(t^2+4*t+10)*t^5 := by
  rw [sum9]
  norm_num [Finset.sum_range_succ,Nat.choose]
  linear_combination (-3*t^5-4*t^6)*(zero13 (F:=F))

lemma right_nine (t : F) :
    ((1-X)^11*(1+C t*X)^7).coeff 9=3*(t-1)*(t+1)^6 := by
  rw [sum9]
  norm_num [Finset.sum_range_succ,Nat.choose]
  linear_combination (-4+90*t^1-531*t^2+1245*t^3-1245*t^4+531*t^5-90*t^6+4*t^7)*(zero13 (F:=F))

end MF01.LastGate.ContactLift
