import NLA.MF01.TwinsQuarticExact

/-! Combine both corrected fifth rows. Cancellation of the opposite
linear terms is done in the original ring before reducing the quotient. -/
open Polynomial IsLocalRing
namespace MF01.LastGate.ContactLift.Ends.Twins
open Zoom
variable {V : ValuationSubring AlgClosureReal} {c : IntegralUnit V 12 14}
local notation "π" => residue V
variable {f : Frame c} {g : Blocks f} {r : Roots g}
variable {z : Chart r} {H j : ResidueField V} {I Z Q : V[X]} {w : V}


variable [CharP (ResidueField V) 13]

lemma Silent.even_cubics (h : Silent z H j I Z Q w) (hH : H=0)
    (h4 : ((z.P.map π)^2).coeff 4≠0) : π (z.U.coeff 3)=0 ∧ π (z.W.coeff 3)=0 := by
  obtain ⟨_,hq,b,d,_,_,hr⟩ := h.even_form hH h4
  constructor
  · have he := coeff_dvd_sub hr.quartic (by decide : 1<5)
    rw [coeff_reflect,revAt_le (by decide : 1≤4),coeff_map,even_expand,← map_pow,
      coeff_expand (by decide : 0<2),if_neg (by decide)] at he
    exact he
  rw [← coeff_map,(h.right.pure hq).1,coeff_X_pow,if_neg (by decide)]

lemma Silent.fifth_both (h : Silent z H j I Z Q w) (hH : H=0)
    (h4 : ((z.P.map π)^2).coeff 4≠0) :
    AtOrder z.t (2*((z.P^2).coeff 5+(z.Q^2).coeff 5)-
      3*(z.U.coeff 3+z.W.coeff 3)*z.h) (-6*((z.P.map π)^2).coeff 4) ∧
      z.t∣(z.Q^2).coeff 6-z.h := by
  obtain ⟨x,y,u,v,e⟩ := h.endpoints
  obtain ⟨a,b,d,ha,hb,hd⟩ := h.full.exact_slopes e
  obtain ⟨l,hl,hl'⟩ := (h.read_left hH e).five
  have hR := h.read_right hH e
  obtain ⟨k,hk,hk'⟩ := hR.five
  obtain ⟨hu,hw⟩ := h.even_cubics hH h4
  obtain ⟨_,_,hz,hx⟩ := e.late h.toLate hH
  rw [ha] at hl
  rw [hb] at hk
  constructor
  · refine ⟨2*l+2*k+4*(u-x)+2*z.U.coeff 3*a+2*z.W.coeff 3*b+z.t^3*d,?_,?_⟩
    · linear_combination 2*hl+2*hk+hd
    simp only [map_add,map_mul,map_sub,map_ofNat,map_pow,hl',hk',hu,hw,hz,hx,z.small]
    linear_combination 2*((z.P.map π)^2).coeff 4*(Outer.thirteen (R:=ResidueField V))
  obtain ⟨k',hh⟩ := hR.six
  rw [hb] at hh
  exact ⟨k'+b,by linear_combination hh⟩

lemma Silent.fifth_left (h : Silent z H j I Z Q w) (hH : H=0)
    (h4 : ((z.P.map π)^2).coeff 4≠0) :
    ∃ c : V, π c=0 ∧
      AtOrder z.t (2*(z.P^2).coeff 5-3*z.U.coeff 3*z.h-c*(z.U^2-z.P).coeff 3)
        (-6*((z.P.map π)^2).coeff 4) := by
  obtain ⟨c,d,hc,hd,hr⟩ := z.fifth_law (h.even_form hH h4).2.1
  obtain ⟨⟨w,hw,hw'⟩,v,hv⟩ := h.fifth_both hH h4
  obtain ⟨u,hu⟩ := z.lower_sum
  obtain ⟨k,hk,_⟩ := h.nextR
  have hz := (h.even_cubics hH h4).2
  refine ⟨c,hc,w-c*u-d*k-3*z.W.coeff 3*v,?_,?_⟩
  · linear_combination hw-hr-c*hu-d*hk-3*z.W.coeff 3*hv
  simp only [map_mul,map_sub,hc,hd,hz,hw',zero_mul,mul_zero,sub_zero]

end MF01.LastGate.ContactLift.Ends.Twins
