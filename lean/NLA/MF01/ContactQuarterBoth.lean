import NLA.MF01.ContactQuarterDual
import NLA.MF01.ContactQuarterRead

/-! Two forbidden improvements to the right endpoint congruence.
The argument applies without any rank assumptions, even at t=5. -/
open Polynomial
namespace MF01.LastGate.ContactLift.Quarter
open Single CrossLift Digits13 Digits13.Form
variable {F : Type*} [Field F] [CharP F 13] {A S B L E : F[X]} {t u : F}
local notation "ι" => (algebraMap F[X] (FractionRing F[X]))
local instance : CharP (FractionRing F[X]) 13 :=
  CharP.of_ringHom_of_ne_zero ((ι).comp C) 13 (by decide)

lemma first_column (t : F) : HR F=poly t 0 NoThirteen.col := by
  have h := NoThirteen.eq_hr.eq (ι (C t)) (ι (C 0)) (ι X)
  have ha := Test.eval_h t
  unfold Assign at ha
  rw [ha,eval_stk] at h
  exact IsFractionRing.injective F[X] (FractionRing F[X]) h

lemma second_column (t : F) :
    X^6*(X-1)^7∣(X-1)^3*((X^3*(X+C t))^2)^2-poly t 0 NoTen.col := by
  have h := NoTen.congruent.eq (ι (C t)) (ι (C 0)) (ι X)
  have hr : Assign t 0 ((X₃-1)^3*(X₃^6*(X₃+X₁)^2)^2)
      ((X-1)^3*((X^3*(X+C t))^2)^2) := by
    simp only [Assign,ev_mul,ev_pow,ev_sub,ev_add,ev_X₃,ev_X₁,ev_one,
      map_mul,map_pow,map_sub,map_add,map_one]
    ring
  have he : Assign t 0 (X₃^6*(X₃-1)^7) (X^6*(X-1)^7) := by
    simp only [Assign,ev_mul,ev_pow,ev_sub,ev_X₃,ev_one,map_mul,map_pow,map_sub,map_one]
  unfold Assign at hr he
  rw [hr,ev_add,ev_mul,he,eval_stk,eval_stk,← map_mul,← map_add] at h
  exact ⟨_,sub_eq_of_eq_add (IsFractionRing.injective F[X] (FractionRing F[X]) h)⟩

lemma two_zero (ha : A.natDegree≤12) (hz : A≠0)
    (hl : X^6∣A) (hr : (X-1)^6∣A+C u) : Two (HR F) A := by
  have hd : HR F∣A+C u*J F := by
    apply coprime01.pow.mul_dvd
    · exact dvd_add hl (dvd_mul_of_dvd_right hermite_parts.1 _)
    have hy := (pow_dvd_pow _ (by decide : 6≤7)).trans (hermite_parts (F:=F)).2
    convert dvd_add hr (dvd_mul_of_dvd_right hy (C u)) using 1
    ring
  obtain ⟨Q,hq⟩ := hd
  have hh : (HR F).natDegree=12 := by
    rw [HR,(monic_X.pow 6).natDegree_mul ((show (X-1:F[X]).Monic by
      simpa using monic_X_sub_C (1:F)).pow 6),natDegree_X_pow,deg_right]
  have h0 : Q.natDegree=0 := by
    by_cases h : Q=0
    · simp [h]
    have h1 := natDegree_add_le_of_degree_le ha ((natDegree_C_mul_le u _).trans degreeJ)
    rw [hq,natDegree_mul (ne_zero_of_natDegree_gt (by omega : 0<(HR F).natDegree)) h,hh] at h1
    omega
  apply two (x:=-u) (y:=Q.coeff 0) hz
  rw [map_neg,← eq_C_of_natDegree_eq_zero h0]
  linear_combination hq

lemma two_deep {z : F} (ha : A.natDegree≤12) (hz : A≠0)
    (hl : X^6∣A) (hr : (X-1)^7∣A+C u-C z*(X-1)^3*((X^3*(X+C t))^2)^2) :
    Two (poly t 0 NoTen.col) A := by
  let N := poly t 0 NoTen.col
  have hd : X^6*(X-1)^7∣A+C u*J F-C z*N := by
    have hy : X^6∣(X-1)^3*((X^3*(X+C t))^2)^2 := by
      rw [mul_pow,← pow_mul]
      exact dvd_mul_of_dvd_right (dvd_pow (dvd_mul_right _ _) (by decide)) _
    have hh : X^6*(X-1)^7∣A+C u*J F-C z*((X-1)^3*((X^3*(X+C t))^2)^2) := by
      apply coprime01.pow.mul_dvd
      · exact dvd_sub (dvd_add hl (dvd_mul_of_dvd_right hermite_parts.1 _))
          (dvd_mul_of_dvd_right hy _)
      convert dvd_add hr (dvd_mul_of_dvd_right hermite_parts.2 (C u)) using 1
      ring
    unfold N
    convert dvd_add hh (dvd_mul_of_dvd_right (second_column t) (C z)) using 1
    ring
  have hN : N.natDegree≤12 := Data.length_bound _ _ _ (by decide : NoTen.col.length≤13)
  have he : A+C u*J F-C z*N=0 := by
    by_contra hn
    have hh := natDegree_le_of_dvd hd hn
    rw [(monic_X.pow 6).natDegree_mul ((show (X-1:F[X]).Monic by
      simpa using monic_X_sub_C (1:F)).pow 7),natDegree_X_pow,deg_right] at hh
    have h1 : (A+C u*J F-C z*N).natDegree≤12 :=
      (natDegree_sub_le _ _).trans (max_le (natDegree_add_le_of_degree_le ha
        ((natDegree_C_mul_le _ _).trans degreeJ)) ((natDegree_C_mul_le _ _).trans hN))
    omega
  apply two (x:=-u) (y:=z) hz
  rw [map_neg]
  unfold N at he
  linear_combination he

theorem necessary_pair (ht : t≠0) (ht' : 1+t≠0)
    (hb : B=oct t) (h8 : B.natDegree=8)
    (ha : A.natDegree≤12) (hz : A≠0) (hl : X^6∣A)
    (hT : Tail S B A L E) (hr : EitherSide t B E (L^2)) :
    (¬(X-1)^6∣A+C u) ∧
    ∀ z : F, ¬(X-1)^7∣A+C u-C z*(X-1)^3*((X^3*(X+C t))^2)^2 := by
  have hB : B=poly t 0 Test.m.b := hb.trans (Test.eval_oct t).symm
  constructor
  · intro h
    have h2 := two_zero ha hz hl h
    rw [first_column t] at h2
    have hw := Dual.vanish NoThirteen.witness NoThirteen.correct hB h8 h2 hT hr
    rw [ev_X₁] at hw
    exact ht hw
  intro z h
  have h2 := two_deep ha hz hl h
  have hw := Dual.vanish NoTen.witness NoTen.correct hB h8 h2 hT hr
  rw [ev_add,ev_X₁,ev_one,add_comm] at hw
  exact ht' hw

end MF01.LastGate.ContactLift.Quarter
