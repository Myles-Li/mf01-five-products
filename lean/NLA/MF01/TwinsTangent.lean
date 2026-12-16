import NLA.MF01.TwinsDivideUpper

/-! The double zero fixes the last leading scalar. The sixth row
and the endpoint interpolant now determine both cubic remainders. -/
open Polynomial IsLocalRing
namespace MF01.LastGate.ContactLift.Ends.Twins
open Zoom


variable {F : Type*} [Field F] {a x u v w : F} {L : F[X]}

lemma slope_zero (he : L=C a*(X^2*(X-1)^2+4*X*(X-1))+C x*(1-X))
    (hd : (X-1)^6∣X^4*(X-1)^4*L) : 4*a=x := by
  obtain ⟨N,hN⟩ := hd
  have h : X^4*(C a*(X^2*(X-1)+4*X)-C x)=(X-1)*N := by
    apply mul_left_cancel₀ (pow_ne_zero 5 (Triple.y_monic F).ne_zero)
    rw [he] at hN
    linear_combination hN
  have hr := congrArg (eval (1:F)) h
  simp only [eval_mul,eval_pow,eval_X,eval_sub,eval_add,eval_C,eval_one,
    sub_self,one_pow,mul_zero,zero_add,one_mul,mul_one,zero_mul] at hr
  norm_num at hr
  linear_combination hr

lemma rho_ratio [CharP F 13] (hx : x≠0) (ha : 4*a=x)
    (hs : a=0 ∨ 2*a*w= -x*(-u-10*w)) (hr : u+v+20*w=0) :
    u= -3*w ∧ v= -4*w := by
  have he := hs.resolve_left (fun hz => hx (by rw [← ha,hz,mul_zero]))
  have hu : u= -3*w := by
    apply mul_left_cancel₀ (mul_ne_zero (two_unit13 (F:=F)) hx)
    linear_combination w*ha-2*he-x*w*(Outer.thirteen (R:=F))
  exact ⟨hu,by linear_combination hr-hu-w*(Outer.thirteen (R:=F))⟩

variable {V : ValuationSubring AlgClosureReal} {c : IntegralUnit V 12 14}
local notation "π" => residue V
variable {f : Frame c} {g : Blocks f} {r : Roots g}
variable {z : Chart r} {H j : ResidueField V} {I Z Q : V[X]} {w₀ : V}

variable [CharP (ResidueField V) 13]

lemma LineData.tangent {M : V[X]} {g₀ : ResidueField V} (a : LineData z I w₀ M g₀)
    (h : Tilted z H j I Z Q w₀) (hj : j≠0) (h4 : ((z.P.map π)^2).coeff 4≠0) :
    4*g₀=((z.P.map π)^2).coeff 4 ∧ z.rhoL= -3*π w₀ ∧ z.rhoR= -4*π w₀ := by
  have hH := (mul_eq_zero.mp h.separate).resolve_right hj
  have ha := slope_zero a.leading (h.full.double_right a.divide (h.cases hH).1)
  exact ⟨ha,rho_ratio h4 ha a.sixth h.full.row⟩

end MF01.LastGate.ContactLift.Ends.Twins
