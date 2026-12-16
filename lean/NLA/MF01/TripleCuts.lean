import NLA.MF01.TripleFull
import NLA.MF01.TripleFive

/-! Read the normalized remainder at both endpoints without
assuming the new scale is a unit. -/
open Polynomial IsLocalRing
namespace MF01.LastGate.ContactLift.Ends.Triple
variable {V : ValuationSubring AlgClosureReal} {c : IntegralUnit V 12 14}
variable {f : Frame c} {g : Block f} {r : Roots g} {z : Chart r}
local notation "π" => residue V

namespace Layer
variable (h : Layer z)

noncomputable def target := X^12*C (π (h.W.coeff 4))-
  X^3*C (π (z.Q.coeff 4)*π h.l)*f.I.map π

lemma small_part : ∃ G : V[X], C f.d*r.K^2-C f.b*r.N*f.I=C h.q*G ∧ G.map π=0 := by
  obtain ⟨k,hk,hk0⟩ := h.gain
  obtain ⟨v,hv,-⟩ := f.ratio
  refine ⟨C (h.q*k)*(C v*r.K^2-r.N*f.I),?_,?_⟩
  · rw [hv,hk,map_mul,map_mul,map_pow,map_mul];ring
  rw [Polynomial.map_mul,Polynomial.map_C,map_mul,hk0,mul_zero,map_zero,zero_mul]

lemma cuts :
    ∃ G M : V[X], X^3∣f.F-C h.q*G ∧ G.map π=0 ∧
      (X-1)^5∣f.F+C f.u-C h.q*M ∧ M.map π=(X-1)^4*h.target := by
  obtain ⟨G,hG,hG0⟩ := h.small_part
  obtain ⟨T,hT,hT0⟩ := h.cutT
  obtain ⟨R,hR,hR0⟩ := h.cutR
  obtain ⟨U,hU,hU0⟩ := h.cutU
  refine ⟨G,X^12*T+2*X^6*R*r.K-X^3*U*f.I+G,by rw [← hG];exact r.left,hG0,?_,?_⟩
  · have h1 := dvd_mul_of_dvd_right hT (X^12)
    have h2 := dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hR (2*X^6)) r.K
    have h3 := dvd_mul_of_dvd_right ((pow_dvd_pow _ (by decide : 5≤14)).trans g.right) (C f.u)
    have h4 := dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hU (X^3)) f.I
    rw [r.full,hG]
    convert dvd_sub (dvd_sub (dvd_add h1 h2) h3) h4 using 1
    ring
  simp only [Polynomial.map_add,Polynomial.map_mul,Polynomial.map_sub,
    Polynomial.map_pow,Polynomial.map_X,hT0,hR0,hU0,hG0,mul_zero,zero_mul,add_zero,target]
  ring

lemma normalize {p v a : V} {Z : V[X]} (hp : p≠0)
    (hq : h.q=p*a) (hu : f.u=p*v) (hz : f.F=C p*Z) :
    X^3∣Z.map π ∧ (X-1)^5∣Z.map π+C (π v)-C (π a)*((X-1)^4*h.target) := by
  obtain ⟨G,M,hx,hG,hy,hM⟩ := h.cuts
  rw [hz,hq,map_mul,mul_assoc,← mul_sub] at hx
  rw [hz,hu,hq,map_mul,map_mul,mul_assoc,← mul_add,← mul_sub] at hy
  have h1 := Polynomial.map_dvd π (cancel_scalar hp (monic_X.pow 3) hx)
  have h2 := Polynomial.map_dvd π (cancel_scalar hp ((y_monic _).pow 5) hy)
  simp only [Polynomial.map_pow,Polynomial.map_X,Polynomial.map_one,Polynomial.map_sub,
    Polynomial.map_add,Polynomial.map_C,Polynomial.map_mul,hG,hM,mul_zero,sub_zero] at h1 h2
  exact ⟨h1,h2⟩

end Layer
end MF01.LastGate.ContactLift.Ends.Triple
