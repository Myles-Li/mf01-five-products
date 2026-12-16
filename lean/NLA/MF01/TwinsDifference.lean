import NLA.MF01.TwinsFifth

/-! Remove the entire leading degree-twelve direction and compare
the residual coefficient of degree eleven at a common scale. -/
open Polynomial IsLocalRing
namespace MF01.LastGate.ContactLift.Ends.Twins
variable {V : ValuationSubring AlgClosureReal} {c : IntegralUnit V 12 14}
local notation "π" => residue V
variable {f : Frame c} {g : Blocks f} {r : Roots g}

namespace Chart
variable (z : Chart r)

noncomputable def h := z.G.coeff 12
noncomputable def diff := z.G-C z.h*(X^6*(X-1)^6)
noncomputable def l := π ((z.P^2).coeff 5)
noncomputable def q := π ((z.Q^2).coeff 5)
noncomputable def m := (z.U.map π).coeff 3+(z.W.map π).coeff 3

lemma cap : z.diff.natDegree≤11 := by
  have hd := c.prog.degG
  rw [z.gap_eq,natDegree_C_mul (pow_ne_zero _ z.live)] at hd
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  by_cases he : i=12
  · have hy := ((Triple.y_monic V).pow 6).coeff_natDegree
    have hy' : (X-1:V[X]).natDegree=1 := by simpa using natDegree_X_sub_C (1:V)
    rw [natDegree_pow,hy',mul_one] at hy
    rw [diff,he,coeff_sub,coeff_C_mul,coeff_X_pow_mul _ 6 6,hy,mul_one,h,sub_self]
  have hx : (X^6*(X-1)^6:V[X]).natDegree≤12 := by compute_degree
  rw [diff,coeff_sub,coeff_C_mul,coeff_eq_zero_of_natDegree_lt (hd.trans_lt (by omega : 12 < i)),
    coeff_eq_zero_of_natDegree_lt (hx.trans_lt (by omega : 12 < i)),mul_zero,sub_zero]

lemma slope {p a : V} {Z : V[X]} (hp : p≠0) (ht : z.t=p*a)
    (hz : z.diff=C p*Z) :
    8*(Z.map π).coeff 11=12*π a*z.m*π z.h := by
  obtain ⟨N,hB,_,hN⟩ := z.firstB
  have hg := skew c.prog.toSix
  rw [z.gap_eq,coeff_C_mul,coeff_C_mul,mul_left_comm,
    mul_left_comm (3*c.P.coeff 31)] at hg
  have he := mul_left_cancel₀ (pow_ne_zero 10 z.live) hg
  rw [z.traceB hB,ht] at he
  have hh := congrArg (fun P : V[X] => P.coeff 11) hz
  have hy : ((X-1:V[X])^6).coeff 5= -6 := by
    rw [show (X-1:V[X])=X+C (-1) by simp [sub_eq_add_neg],coeff_X_add_C_pow]
    norm_num [Nat.choose]
  rw [diff,coeff_sub,coeff_C_mul,coeff_X_pow_mul _ 6 5,hy,coeff_C_mul,h] at hh
  have hv : 8*Z.coeff 11=12*a*N.coeff 7*z.h := by
    apply mul_left_cancel₀ hp
    rw [h]
    linear_combination he-8*hh
  have hr := congrArg π hv
  rw [map_mul,map_mul,map_mul,map_mul,map_ofNat,map_ofNat,hN] at hr
  rw [coeff_map];exact hr

lemma cuts {p a w : V} {Z : V[X]} (hp : p≠0) (ht : z.t=p*a) (hw : z.v=p*w)
    (hz : z.diff=C p*Z) :
    X^6∣Z.map π-C (π a*z.l)*X^5 ∧ (X-1)^6∣Z.map π+C (π w)-C (π a*z.q)*(X-1)^5 := by
  obtain ⟨M,hM,hM0⟩ := z.cutL
  obtain ⟨N,hN,hN0⟩ := z.cutR
  rw [ht,map_mul] at hM
  rw [ht,hw,map_mul,map_mul] at hN
  unfold diff at hz
  have hx : X^6∣C p*(Z-C a*M) := by
    convert dvd_sub hM (dvd_mul_of_dvd_right (dvd_mul_right (X^6) ((X-1)^6)) (C z.h)) using 1
    linear_combination -hz
  have hy : (X-1)^6∣C p*(Z+C w-C a*N) := by
    convert dvd_sub hN (dvd_mul_of_dvd_right (dvd_mul_left ((X-1)^6) (X^6)) (C z.h)) using 1
    linear_combination -hz
  have h1 := Polynomial.map_dvd π (cancel_scalar hp (monic_X.pow 6) hx)
  have h2 := Polynomial.map_dvd π (cancel_scalar hp ((Triple.y_monic V).pow 6) hy)
  simp only [Polynomial.map_pow,Polynomial.map_X,Polynomial.map_sub,Polynomial.map_add,
    Polynomial.map_mul,Polynomial.map_C,Polynomial.map_one] at h1 h2
  constructor
  · rw [map_mul,l]
    convert dvd_add h1 (dvd_mul_of_dvd_right hM0 (C (π a))) using 1;ring
  rw [map_mul,q]
  convert dvd_add h2 (dvd_mul_of_dvd_right hN0 (C (π a))) using 1;ring

end Chart
end MF01.LastGate.ContactLift.Ends.Twins
