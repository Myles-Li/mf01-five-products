import NLA.MF01.EndsFirst
import NLA.MF01.OuterMonic

/-! In the 12+20 case the first complete remainder is determined
by the value difference. Use ordinary integer identities. -/
open Polynomial
namespace MF01.LastGate.ContactLift.Ends.Triple
variable {F : Type*} [Field F]
noncomputable def oct (F : Type*) [Field F] : F[X] := X^3*(X-1)^5
noncomputable def v (F : Type*) [Field F] : F[X] := -20+45*X-36*X^2+10*X^3
noncomputable def l (F : Type*) [Field F] : F[X] := -20-55*X-111*X^2
variable {S B A L E : F[X]} {u : F}

lemma oct_coeff (hb : B=oct F) :
    B.coeff 8=1 ∧ B.coeff 7= -5 ∧ B.coeff 6=10 ∧ B.coeff 5= -10 ∧
      B.coeff 4=5 ∧ B.coeff 3= -1 := by
  rw [hb,oct,show (X-1:F[X])=X+C (-1) by simp [sub_eq_add_neg]]
  simp only [coeff_X_pow_mul _ 3 0,coeff_X_pow_mul _ 3 1,coeff_X_pow_mul _ 3 2,
    coeff_X_pow_mul _ 3 3,coeff_X_pow_mul _ 3 4,coeff_X_pow_mul _ 3 5,coeff_X_add_C_pow]
  norm_num [Nat.choose]

lemma bound (hb : B=oct F) (h : Tail S B A L E) : (rem8 B E).natDegree≤6 := by
  have hb8 := (oct_coeff hb).1
  have hn : B.natDegree≤8 := by rw [hb,oct];compute_degree
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  rw [rem8,coeff_sub,coeff_C_mul]
  by_cases he : i=7
  · rw [he,h.skewE,mul_comm,sub_self]
  by_cases he' : i=8
  · rw [he',hb8,mul_one,sub_self]
  rw [coeff_eq_zero_of_natDegree_lt (h.degE.trans_lt (by omega : 8 < i)),
    coeff_eq_zero_of_natDegree_lt (hn.trans_lt (by omega : 8 < i)),mul_zero,sub_zero]

lemma remainder (hb : B=oct F) (h : Tail S B A L E)
    (hx : X^6∣A) (hy : (X-1)^4∣A+C u) : rem8 B E=C u*(X^3*v F) := by
  have hm : (X-1:F[X]).Monic := by simpa using monic_X_sub_C (1:F)
  have hd : B∣A-rem8 B E := by refine ⟨L+C (E.coeff 8),?_⟩;rw [h.equation,rem8];ring
  have h1 : X^3∣A-rem8 B E := (show X^3∣B by rw [hb,oct];exact dvd_mul_right _ _).trans hd
  have h2 : (X-1)^4∣A-rem8 B E := (show (X-1)^4∣B by
    rw [hb,oct];exact dvd_mul_of_dvd_right (pow_dvd_pow _ (by decide)) _).trans hd
  apply Outer.agree ((monic_X.pow 3).mul (hm.pow 4)) _ (bound hb h)
  · unfold v;compute_degree
  · apply coprime01.pow.mul_dvd
    · have h3 := (dvd_sub_right ((pow_dvd_pow X (by decide : 3≤6)).trans hx)).mp h1
      exact dvd_sub h3 (dvd_mul_of_dvd_right (dvd_mul_right _ _) _)
    have h3 : (X-1)^4∣C u*(X^3*v F)+C u := by
      refine ⟨C u*(1+4*X+10*X^2),?_⟩
      unfold v;ring
    convert dvd_sub (dvd_sub hy h2) h3 using 1
    ring
  rw [(monic_X.pow 3).natDegree_mul (hm.pow 4),natDegree_X_pow,deg_right]
  decide

lemma quotient (hb : B=oct F) (h : Tail S B A L E)
    (hx : X^6∣A) (hy : (X-1)^4∣A+C u) :
    X^3∣L+C (E.coeff 8)-C u*l F := by
  have he := remainder hb h hx hy
  have ht : A=X^3*((X-1)^5*(L+C (E.coeff 8))+C u*v F) := by
    rw [rem8,hb,oct] at he
    rw [h.equation,hb,oct];linear_combination he
  rw [ht,show (6:ℕ)=3+3 by decide,pow_add,mul_dvd_mul_iff_left (pow_ne_zero _ X_ne_zero)] at hx
  have hl : X^3∣(X-1)^5*l F+v F := by
    refine ⟨-195+660*X-855*X^2+500*X^3-111*X^4,?_⟩
    unfold l v;ring
  apply (show IsCoprime ((X:F[X])^3) ((X-1)^5) from coprime01.pow).dvd_of_dvd_mul_left
  convert dvd_sub hx (dvd_mul_of_dvd_right hl (C u)) using 1
  ring

end MF01.LastGate.ContactLift.Ends.Triple
