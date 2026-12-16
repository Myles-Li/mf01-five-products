import NLA.MF01.TwinsWindowMod

/-! At both endpoints the fifth row reads the slope of the full quotient
modulo any common divisor of the first scale and the quotient. -/
open Polynomial IsLocalRing
namespace MF01.LastGate.ContactLift.Ends.Twins
open Zoom
variable {V : ValuationSubring AlgClosureReal} {c : IntegralUnit V 12 14}
local notation "π" => residue V
variable {f : Frame c} {g : Blocks f} {r : Roots g}
variable {z : Chart r} {H j : ResidueField V} {I Z Q : V[X]} {w : V}
variable {R : Type*} [CommRing R] {φ : V →+* R} {x y u v : V}


namespace Chart.Layer
variable (l : Layer z I Z w) (ht : φ z.t=0) (hI : I.map φ=0)
include l ht hI

lemma left_mod5 (hx : I.coeff 0=z.t^2*x) (hy : I.coeff 1=z.t*y) :
    φ ((z.P^2).coeff 5)=φ y := by
  obtain ⟨A,hA,ha⟩ := zoom_mod (m:=2) ht (by decide) z.fitP
    (by rw [unshift_mod φ ht z.fitQ,eval_pow,eval_sub,eval_X,eval_one];ring) z.product
  have he' : c.B-r.lower.P*r.lower.Q=C (z.t^5)*(C z.b*r.lower.K) := by
    simp only [r.lower.product,z.lower,map_mul];ring
  obtain ⟨D,hD,hd⟩ := zoom_mod (m:=1) ht (by decide) z.fitU
    (by rw [unshift_mod φ ht z.fitW,eval_pow,eval_sub,eval_X,eval_one];ring) he'
  have he : Window 12 z.t c.S c.B I Z A D := by
    refine ⟨z.live,hA,hD,?_⟩
    rw [← l.quotient,← z.gap_eq,sub_sub_cancel]
    exact c.left
  have h5 := he.row_mod ht hx hy 3 (by decide) (by decide)
  rw [ha,hd,← coeff_map,hI,coeff_zero,coeff_map _ 5,coeff_map _ 4,
    coeff_eq_zero_of_natDegree_lt (z.fitU.degree.trans_lt (by decide : 4<5)),
    z.fitU.top,map_zero,map_one,zero_mul,zero_add,one_mul,mul_zero,add_zero] at h5
  rw [← coeff_map,Polynomial.map_pow];exact h5

lemma right_mod5 (hx : (taylor 1 I).coeff 0=z.t^2*u) (hy : (taylor 1 I).coeff 1=z.t*v) :
    φ ((z.Q^2).coeff 5)=φ v := by
  have hs := congrArg (taylor (1:V)) z.product
  rw [map_sub,taylor_mul,mul_comm (taylor 1 r.upper.P),taylor_mul,taylor_C] at hs
  obtain ⟨A,hA,ha⟩ := zoom_mod (m:=2) ht (by decide) z.fitQ
    (by rw [map_taylor,map_one,fit_mod φ ht z.fitP,taylor_pow,taylor_X,map_one];simp) hs
  have he : c.B-r.lower.P*r.lower.Q=C (z.t^5)*(C z.b*r.lower.K) := by
    simp only [r.lower.product,z.lower,map_mul];ring
  have hb := congrArg (taylor (1:V)) he
  rw [map_sub,taylor_mul,mul_comm (taylor 1 r.lower.P),taylor_mul,taylor_C] at hb
  obtain ⟨D,hD,hd⟩ := zoom_mod (m:=1) ht (by decide) z.fitW
    (by rw [map_taylor,map_one,fit_mod φ ht z.fitU,taylor_pow,taylor_X,map_one];simp) hb
  have he : Window 14 z.t (taylor 1 c.S) (taylor 1 c.B)
      (taylor 1 I) (taylor 1 Z+C w) A D := by
    refine ⟨z.live,hA,hD,?_⟩
    have ht : c.P-C c.θ=c.S^2-C (z.t^10)*(c.B*I+C (z.t^3)*(Z+C w)) := by
      rw [mul_add (C (z.t^3)),← add_assoc,← l.quotient,mul_add (C (z.t^10)),
        ← sub_sub,← z.gap_eq,sub_sub_cancel,l.endpoint]
      simp only [map_mul,map_pow];ring
    have hh := Local.shift.mp c.right
    rw [ht,map_sub,taylor_pow,taylor_mul,taylor_C,map_add,taylor_mul,taylor_mul,
      taylor_C,map_add,taylor_C] at hh
    exact hh
  have h5 := he.row_mod ht hx hy 3 (by decide) (by decide)
  rw [ha,hd,← coeff_map,map_taylor,hI,map_zero,coeff_zero,coeff_map _ 5,coeff_map _ 4,
    coeff_eq_zero_of_natDegree_lt (z.fitW.degree.trans_lt (by decide : 4<5)),
    z.fitW.top,map_zero,map_one,zero_mul,zero_add,one_mul,mul_zero,add_zero] at h5
  rw [← coeff_map,Polynomial.map_pow];exact h5

end Chart.Layer

end MF01.LastGate.ContactLift.Ends.Twins
