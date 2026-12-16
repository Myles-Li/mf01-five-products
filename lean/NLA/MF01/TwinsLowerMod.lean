import NLA.MF01.TwinsModJets

/-! The two cubic coefficients in the normalized lower errors
sum to zero modulo the scale. -/
open Polynomial IsLocalRing
namespace MF01.LastGate.ContactLift.Ends.Twins
open Zoom
variable {R : Type*} [CommRing R]


lemma sum_rows {J M : R[X]} {a b : R} (hd : J.natDegree≤6)
    (he : J=C a*X^3*(X-1)^8+X^8*(C b*(X-1)^3)+X^4*(X-1)^4*M) : a+b=0 := by
  have low (A N : R[X]) (d : R)
      (hh : X^4∣A-X^3*(C d*N)) (hn : N.eval 0=1) :
      (∀ i, i<3 → A.coeff i=0) ∧ A.coeff 3=d := by
    have hv (i : ℕ) (hi : i<4) : A.coeff i=(X^3*(C d*N)).coeff i := by
      have hu := X_pow_dvd_iff.mp hh i hi
      rwa [coeff_sub,sub_eq_zero] at hu
    refine ⟨fun i hi => ?_,?_⟩
    · rw [hv i (by omega)]
      exact X_pow_dvd_iff.mp (dvd_mul_right (X^3) (C d*N)) i hi
    rw [hv 3 (by decide),coeff_X_pow_mul _ 3 0,coeff_C_mul,coeff_zero_eq_eval_zero,hn,mul_one]
  have hx := low J ((X-1)^8) a
    ⟨X^4*C b*(X-1)^3+(X-1)^4*M,by rw [he];ring⟩
    (by rw [eval_pow,eval_sub,eval_X,eval_one];ring)
  have hy := low (taylor 1 J) ((X+1)^8) b
    ⟨C a*(X+1)^3*X^4+(X+1)^4*taylor 1 M,by
      rw [he]
      simp only [map_add,taylor_mul,taylor_pow,taylor_X,map_sub,taylor_C,taylor_one,
        map_one,add_sub_cancel_right];ring⟩ (by simp)
  rw [← hx.2,← hy.2];exact jet_three_sum hd hx.1 hy.1

variable {V : ValuationSubring AlgClosureReal} {c : IntegralUnit V 12 14}
local notation "π" => residue V
variable {f : Frame c} {g : Blocks f} {r : Roots g}

namespace Chart
variable (z : Chart r)

lemma lower_eq :
    z.J=C z.b*r.lower.T*r.upper.Q+r.lower.P^2*(C z.b*r.lower.D)+
      C z.b*r.lower.K*(c.B+r.lower.P*r.lower.Q)-C (z.t^5)*(C z.a*r.upper.K) := by
  have h1 := r.lower.sqP
  have h2 := r.lower.sqQ
  have h3 := r.lower.product
  have h4 := z.J_eq
  have h5 := z.product
  apply mul_left_cancel₀ (C_ne_zero.mpr (pow_ne_zero 5 z.live))
  simp only [z.lower,map_mul,map_pow] at h1 h2 h3 h4 h5 ⊢
  linear_combination -h4-h5+r.upper.Q*h1+r.lower.P^2*h2+
    (c.B+r.lower.P*r.lower.Q)*h3

lemma lower_mod (φ : V →+* R) (ht : φ z.t=0) :
    φ ((z.U^2-z.P).coeff 3)+φ ((z.W^2-z.Q).coeff 3)=0 := by
  have hB : c.B.map φ=X^4*(X-1)^4 := by
    obtain ⟨N,hB,_⟩ := z.bothB
    rw [hB,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_pow,
      Polynomial.map_sub,Polynomial.map_X,Polynomial.map_one,Polynomial.map_mul,Polynomial.map_C,
      ht,map_zero,zero_mul,add_zero]
  have hd := c.prog.degJ
  rw [z.J_eq,natDegree_C_mul (pow_ne_zero _ z.live)] at hd
  have hl := z.lowL.mod3 φ ht ((natDegree_C_mul_le _ _).trans_lt r.lower.degT)
  have hr := z.lowR.mod3 φ ht (by
    rw [natDegree_taylor];exact (natDegree_C_mul_le _ _).trans_lt r.lower.degD)
  rw [map_taylor,map_one] at hr
  have hh := congrArg (taylor (-1:R)) hr
  rw [taylor_taylor,neg_add_cancel,taylor_zero,taylor_mul,taylor_C,taylor_pow,taylor_X,map_neg,
    map_one,← sub_eq_add_neg] at hh
  apply sum_rows (M:=2*(C z.b*r.lower.K).map φ) (natDegree_map_le.trans hd)
  have hk : (C (z.t^5)*(C z.a*r.upper.K)).map φ=0 := by
    rw [Polynomial.map_mul,Polynomial.map_C,map_pow,ht,zero_pow (by decide : (5:ℕ)≠0),map_zero,zero_mul]
  rw [z.lower_eq,Polynomial.map_sub,hk,Polynomial.map_add,Polynomial.map_add,
    Polynomial.map_mul,hl,unshift_mod φ ht z.fitQ,Polynomial.map_mul,
    Polynomial.map_pow,fit_mod φ ht z.fitU,hh,Polynomial.map_mul,
    Polynomial.map_add,hB,Polynomial.map_mul,Polynomial.map_mul,fit_mod φ ht z.fitU,unshift_mod φ ht z.fitW]
  ring

end Chart

end MF01.LastGate.ContactLift.Ends.Twins
