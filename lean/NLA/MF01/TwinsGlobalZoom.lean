import NLA.MF01.TwinsForced

/-! Zoom the global octic and its successor at either fixed
endpoint, with the leading polynomial of each retained. -/
open Polynomial IsLocalRing
namespace MF01.LastGate.ContactLift.Ends.Twins
open Zoom
variable {V : ValuationSubring AlgClosureReal}
local notation "π" => residue V


variable {P Q U W A K : V[X]} {t : V} {n m : ℕ}

lemma map_shrunk (ht : π t=0) (Q : V[X]) :
    (Q.comp (C t*X)).map π=C ((Q.map π).eval 0) := by
  ext i
  rw [coeff_map,comp_C_mul_X_coeff,map_mul,map_pow,ht,coeff_C]
  by_cases hi : i=0
  · rw [if_pos hi,hi,pow_zero,mul_one,← coeff_map,coeff_zero_eq_eval_zero]
  rw [if_neg hi,zero_pow hi,mul_zero]

lemma zoom_product (ht : π t=0) (hm : 0<m) (h : Fits t n P U)
    (hq : (Q.map π).eval 0=1) (he : A-P*Q=C (t^(n+m))*K) :
    ∃ D : V[X], A.comp (C t*X)=C (t^n)*D ∧ D.map π=U.map π := by
  refine ⟨U*Q.comp (C t*X)+C (t^m)*K.comp (C t*X),?_,?_⟩
  · rw [sub_eq_iff_eq_add.mp he,add_comp,mul_comp,C_comp,mul_comp,fit_comp h,
      pow_add,map_mul];ring
  rw [Polynomial.map_add,Polynomial.map_mul,map_shrunk ht,hq,map_one,mul_one,
    Polynomial.map_mul,Polynomial.map_C,map_pow,ht,zero_pow hm.ne',map_zero,zero_mul,add_zero]

variable {c : IntegralUnit V 12 14} {f : Frame c} {g : Blocks f} {r : Roots g}

namespace Chart
variable (z : Chart r)

lemma zoom_left :
    ∃ A D : V[X], c.S.comp (C z.t*X)=C (z.t^8)*A ∧ A.map π=z.P.map π ∧
      c.B.comp (C z.t*X)=C (z.t^4)*D ∧ D.map π=z.U.map π := by
  obtain ⟨A,hA,ha⟩ := zoom_product (m:=2) z.small (by decide) z.fitP
    (by rw [r.upper.redQ,eval_pow,eval_sub,eval_X,eval_one];ring) z.product
  have he : c.B-r.lower.P*r.lower.Q=C (z.t^5)*(C z.b*r.lower.K) := by
    simp only [r.lower.product,z.lower,map_mul];ring
  obtain ⟨D,hD,hd⟩ := zoom_product (m:=1) z.small (by decide) z.fitU
    (by rw [r.lower.redQ,eval_pow,eval_sub,eval_X,eval_one];ring) he
  exact ⟨A,D,hA,ha,hD,hd⟩

lemma zoom_right :
    ∃ A D : V[X], (taylor 1 c.S).comp (C z.t*X)=C (z.t^8)*A ∧ A.map π=z.Q.map π ∧
      (taylor 1 c.B).comp (C z.t*X)=C (z.t^4)*D ∧ D.map π=z.W.map π := by
  have hs := congrArg (taylor (1:V)) z.product
  rw [map_sub,taylor_mul,mul_comm (taylor 1 r.upper.P),taylor_mul,taylor_C] at hs
  obtain ⟨A,hA,ha⟩ := zoom_product (m:=2) z.small (by decide) z.fitQ
    (by rw [map_taylor,map_one,r.upper.redP,taylor_pow,taylor_X,map_one];simp) hs
  have he : c.B-r.lower.P*r.lower.Q=C (z.t^5)*(C z.b*r.lower.K) := by
    simp only [r.lower.product,z.lower,map_mul];ring
  have hb := congrArg (taylor (1:V)) he
  rw [map_sub,taylor_mul,mul_comm (taylor 1 r.lower.P),taylor_mul,taylor_C] at hb
  obtain ⟨D,hD,hd⟩ := zoom_product (m:=1) z.small (by decide) z.fitW
    (by rw [map_taylor,map_one,r.lower.redP,taylor_pow,taylor_X,map_one];simp) hb
  exact ⟨A,D,hA,ha,hD,hd⟩

end Chart

end MF01.LastGate.ContactLift.Ends.Twins
