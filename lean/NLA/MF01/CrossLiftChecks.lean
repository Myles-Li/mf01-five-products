import NLA.MF01.CrossLiftAxisWeight

open Polynomial
namespace MF01.LastGate.CrossLift
open Digits13 Digits13.Form

variable {F : Type*} [Field F]

structure Checks (z : F) (D B : F[X]) (x y : F) (A : F[X]) : Prop where
  unit : z≠0
  nonzero : x≠0 ∨ y≠0
  hD : D.natDegree≤3
  hA : A.natDegree≤4
  zero : A.coeff 0=0
  cols : comb x y (read B.coeff (direct (D.coeff 2) (D.coeff 1)).coeff)
    (read B.coeff (wt (z^2)*D^2).coeff)=actual A

variable {z x y : F} {D S B L E A U : F[X]}

lemma checks (h : Face z D S B L E) (ht : Tests B (axisPair z D x y) A U)
    (hn : x≠0 ∨ y≠0) : Checks z D B x (y*z^14) A := by
  refine ⟨h.unit,hn.imp_right (fun he => mul_ne_zero he (pow_ne_zero _ h.unit)),
    h.degree.le,ht.degT,ht.zero,?_⟩
  rw [← read_comb,← ht.packet h.rows.degB h.rows.topB]
  congr 1
  funext i
  rw [axisPair,wt_pascal,coeff_sub,coeff_C_mul,coeff_C_mul,mul_assoc (C (z^14)),
    coeff_C_mul,mul_assoc]

namespace Model
variable (u : Model)

structure Blocked (z : F) : Prop where
  visible : ev 0 (z^2) 0 u.q.first=0 → ev 0 (z^2) 0 u.q.second=0 → False
  fifth : ev 0 (z^2) 0 u.h=0 → ev 0 (z^2) 0 u.a.1=0 → False

variable [CharP F 13]

lemma blocked (hc : Checks z D B x y A)
    (hd : D^2=poly 0 (z^2) u.m) (hb : B=poly 0 (z^2) u.b)
    (hv : direct (D.coeff 2) (D.coeff 1)=poly 0 (z^2) u.v)
    (hk : wt (z^2)*D^2=poly 0 (z^2) u.k)
    (hs : u.Blocked z) : x≠0 ∧ ¬Along D B A := by
  have ht := hc.cols
  have ha : ev (0:F) (z^2) 0 2=2 := ev_num _ _ _ 2
  constructor
  · intro hx
    have hy := hc.nonzero.resolve_left (not_not.mpr hx)
    rw [hx,hb,hk] at ht
    have h1 := congrArg Packet.first ht
    have h2 := congrArg Packet.second ht
    simp only [comb,actual,zero_mul,zero_sub,neg_eq_zero] at h1 h2
    have h3 := (mul_eq_zero.mp h1).resolve_left hy
    have h4 := (mul_eq_zero.mp h2).resolve_left hy
    simp only [read,poly_coeff] at h3 h4
    apply hs.visible
    · simp only [q,read,ev_sub,ev_mul,ha]
      exact h3
    simp only [q,read,ev_sub,ev_mul]
    exact h4
  intro hp
  obtain ⟨hh,hi,-⟩ := obstruct hc.nonzero ht (quad_actual B hc.zero hc.hA hc.hD hp)
  rw [hb,hv,hk] at hh
  rw [hb,hv,hk,hd] at hi
  simp only [quad,one,comb,det,read,poly_coeff,Prod.mk.injEq] at hh hi
  apply hs.fifth
  · simp only [h,p,q,det,read,ev_sub,ev_mul,ha]
    exact hh
  simp only [a,p,q,quad,one,comb,read,ev_add,ev_sub,ev_mul,ha]
  exact hi.1

end Model
end MF01.LastGate.CrossLift
