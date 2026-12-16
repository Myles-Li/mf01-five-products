import NLA.MF01.TwinsPhysical

/-! Cancel the common scale over the valuation ring, then take
four coefficients at each marked point. -/
open Polynomial IsLocalRing
namespace MF01.LastGate.ContactLift.Ends.Twins
open Zoom
variable {V : ValuationSubring AlgClosureReal} {c : IntegralUnit V 12 14}
local notation "π" => residue V
variable {f : Frame c} {g : Blocks f} {r : Roots g}


variable {t p a w v : V} {E Z U H M Y : V[X]}

lemma reduced_cut (ht : π t=0) (hm : U.Monic) (hp : p≠0) (he : E=C p*Z)
    (hv : v=p*w) (ha : t^3=p*a)
    (hc : U∣E+C v*H-C (t^3)*M-C (t^5)*Y) :
    U.map π∣Z.map π+C (π w)*H.map π-C (π a)*M.map π := by
  have h5 : t^5=p*(a*t^2) := by rw [← mul_assoc,← ha,← pow_add]
  have hx : U∣C p*(Z+C w*H-C a*M-C (a*t^2)*Y) := by
    convert hc using 1
    rw [he,hv,ha,h5];simp only [map_mul];ring
  have hy := Polynomial.map_dvd π (cancel_scalar hp hm hx)
  simp only [Polynomial.map_sub,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_C,
    show π (a*t^2)=0 by rw [map_mul,map_pow,ht];ring,
    map_zero,zero_mul,sub_zero] at hy
  exact hy

namespace Chart
variable (z : Chart r) {I : V[X]}

lemma fourth_cuts (he : z.G=c.B*I+E) (hp : p≠0) (hz : E=C p*Z)
    (hv : z.v=p*w) (ha : z.t^3=p*a) :
    X^4∣Z.map π-C (π a*z.rhoL)*X^3 ∧
    (X-1)^4∣Z.map π+C (π w)-C (π a*z.rhoR)*(X-1)^3 := by
  obtain ⟨Y,hy⟩ := z.physicalL he
  obtain ⟨N,hn⟩ := z.physicalR he
  have h1 := reduced_cut z.small r.lower.monicP hp hz hv ha hy
  have h2 := reduced_cut z.small r.lower.monicQ hp hz hv ha hn
  rw [r.lower.redP,Polynomial.map_mul,z.liftL_map,g.redR] at h1
  rw [r.lower.redQ,Polynomial.map_mul,z.liftR_map,g.redL] at h2
  have hl := Polynomial.map_dvd π g.left
  rw [Polynomial.map_pow,Polynomial.map_X] at hl
  have hr := Polynomial.map_dvd π g.right
  rw [Polynomial.map_pow,Polynomial.map_sub,Polynomial.map_X,Polynomial.map_one,
    Polynomial.map_sub,Polynomial.map_one] at hr
  have hx : X∣(X-1:(ResidueField V)[X])^16-1 := by
    rw [X_dvd_iff,coeff_zero_eq_eval_zero];simp;ring
  have hu : (X-1:(ResidueField V)[X])∣X^16-1 := by
    rw [← map_one (C : ResidueField V →+* (ResidueField V)[X]),dvd_iff_isRoot,IsRoot];simp
  constructor
  · obtain ⟨M,hM⟩ := dvd_sub h1 (dvd_mul_of_dvd_right
      ((pow_dvd_pow _ (by decide : 4≤12)).trans hl) (C (π w)))
    obtain ⟨P,hP⟩ := hx
    rw [map_mul]
    exact ⟨M+C (π a)*C z.rhoL*P,by linear_combination hM+C (π a)*C z.rhoL*X^3*hP⟩
  obtain ⟨M,hM⟩ := dvd_sub h2 (dvd_mul_of_dvd_right
    ((pow_dvd_pow _ (by decide : 4≤14)).trans hr) (C (π w)))
  obtain ⟨P,hP⟩ := hu
  rw [map_mul]
  exact ⟨M+C (π a)*C z.rhoR*P,by linear_combination hM+C (π a)*C z.rhoR*(X-1)^3*hP⟩

end Chart

end MF01.LastGate.ContactLift.Ends.Twins
