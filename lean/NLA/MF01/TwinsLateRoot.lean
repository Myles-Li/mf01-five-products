import NLA.MF01.TwinsTwelfth

/-! A common local root for the two sides. The quadratic and the linear
displacement cannot both have top degree. No separability is needed. -/
open Polynomial IsLocalRing
namespace MF01.LastGate.ContactLift.Ends.Twins
open Zoom
variable {F : Type*} [Field F] {P U D : F[X]} {x y b H : F}

variable {i u v w : F} {k : ℕ}

noncomputable def lateInput (u v w : F) := two u v^2*(1+C w*X)
noncomputable def lateOctic (u v w : F) := two u v*(1+C w*X)^7

structure LateRoot (P U : F[X]) (i u v w : F) : Prop where
  thin : v*w=0
  read : Read P U (lateInput u v w) 0 i
  fifth : i=3*(w-u)^5-2*u*v*(v-3*u^2)
  octic : reflect 8 P=lateOctic u v w
  product : reflect 16 (P^2)=lateInput u v w*(1+C (w^13)*X^13)
  cubic : rho P U=w^13

variable [CharP F 13]

lemma late_octic (hs : Side k P U 0 i) (ht : v*w=0)
    (hr : Read P U (lateInput u v w) 0 i) : reflect 8 P=lateOctic u v w := by
  have hd : (lateOctic u v w).natDegree≤8 := by
    rcases mul_eq_zero.mp ht with rfl|rfl
    · simp only [lateOctic,two,map_zero,zero_mul,add_zero]
      compute_degree
    simp only [lateOctic,two,map_zero,zero_mul,add_zero,one_pow,mul_one]
    compute_degree;decide
  have hz : (two u v).coeff 0=1 := by simp [two,coeff_one]
  have he : X^13∣lateInput u v w^7-lateOctic u v w := by
    unfold lateInput lateOctic
    rw [mul_pow,← pow_mul,show 2*7=13+1 by decide,pow_succ (two u v) 13,← sub_mul,← sub_one_mul]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (unit_thirteen hz) _) _
  apply Outer.agree (n:=8) (monic_X.pow 10) (by rw [natDegree_X_pow];decide)
    (natDegree_reflect_le.trans (max_le le_rfl hs.degP)) hd
  convert dvd_add hr.octic ((pow_dvd_pow _ (by decide : 10≤13)).trans he) using 1
  ring

lemma late_product (hs : Side k P U 0 i) (ho : reflect 8 P=lateOctic u v w) :
    reflect 16 (P^2)=lateInput u v w*(1+C (w^13)*X^13) := by
  have : Fact (Nat.Prime 13) := ⟨by decide⟩
  rw [sq,show (16:ℕ)=8+8 by decide,reflect_mul P P hs.degP hs.degP,ho,← sq,lateOctic,
    mul_pow,← pow_mul,show 7*2=13+1 by decide,pow_succ (1+C w*X) 13,add_pow_char _ _ 13,one_pow,
    mul_pow,map_pow,lateInput];ring

omit [CharP F 13] in
lemma late_cubic (hs : Side k P U 0 i) (hk : 7<k)
    (hp : reflect 16 (P^2)=lateInput u v w*(1+C (w^13)*X^13)) :
    rho P U=w^13 := by
  have hd : (lateInput u v w).natDegree≤5 := by unfold lateInput two;compute_degree
  have he (j : ℕ) (hj : 10 ≤ j) (hj' : j<13) : (P^2).coeff (16-j)=0 := by
    rw [← revAt_le (by omega : j≤16),← coeff_reflect,hp,mul_add,mul_one,coeff_add,
      coeff_eq_zero_of_natDegree_lt (hd.trans_lt (by omega : 5 < j)),
      X_pow_dvd_iff.mp (dvd_mul_of_dvd_right (dvd_mul_left (X^13) _) _) j hj',add_zero]
  have h3 := congrArg (fun T : F[X] => T.coeff 13) hp
  rw [coeff_reflect,revAt_le (by decide : 13≤16),mul_add,mul_one,coeff_add,
    coeff_eq_zero_of_natDegree_lt (hd.trans_lt (by decide : 5<13)),zero_add,← mul_assoc,
    coeff_mul_X_pow _ 13 0,coeff_mul_C] at h3
  rw [hs.third_sub hk (he 11 (by decide) (by decide)),he 12 (by decide) (by decide),
    zero_mul,sub_zero,h3]
  simp [lateInput,two,coeff_zero_eq_eval_zero]

end MF01.LastGate.ContactLift.Ends.Twins
