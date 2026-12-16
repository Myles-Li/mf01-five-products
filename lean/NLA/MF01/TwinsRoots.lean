import NLA.MF01.TwinsLink

/-! Read the four low Taylor conditions from the same two pairs of
local square roots. -/
open Polynomial IsLocalRing
namespace MF01.LastGate.ContactLift.Ends.Twins
variable {V : ValuationSubring AlgClosureReal} {c : IntegralUnit V 12 14}
local notation "π" => residue V
variable {f : Frame c} {g : Blocks f}

structure Roots (g : Blocks f) where
  upper : Link 8 g.L g.R c.S f.d
  lower : Link 4 upper.P upper.Q c.B f.b
  upperL : X^8∣f.A.map π-(X-1)^16*upper.T.map π
  upperR : (X-1)^8∣f.A.map π+C (π f.u)-X^16*upper.D.map π
  lowerL : X^4∣f.J.map π-(X-1)^8*lower.T.map π
  lowerR : (X-1)^4∣f.J.map π-X^8*lower.D.map π

theorem roots [CharP (ResidueField V) 13] (g : Blocks f) : Nonempty (Roots g) := by
  have he : c.S^2-g.L*g.R=C f.d*(f.A+C f.u*g.H) := by
    have hp := g.eqn
    rw [f.value,map_mul] at hp
    linear_combination f.upper+hp
  obtain ⟨p,hx,hy⟩ := coupled (n:=8) (by decide) f.hd g.monicL g.monicR
    g.redL g.redR f.half c.prog.degS c.prog.topS he
  rw [Polynomial.map_add,Polynomial.map_mul,Polynomial.map_C] at hx hy
  have h1 : X^8∣f.A.map π-(X-1)^16*p.T.map π := by
    have hu := Polynomial.map_dvd π g.left
    rw [Polynomial.map_pow,Polynomial.map_X] at hu
    convert dvd_sub hx (dvd_mul_of_dvd_right
      ((pow_dvd_pow _ (by decide : 8≤12)).trans hu) (C (π f.u))) using 1
    ring
  have h2 : (X-1)^8∣f.A.map π+C (π f.u)-X^16*p.D.map π := by
    have hu := Polynomial.map_dvd π g.right
    rw [Polynomial.map_pow,Polynomial.map_sub,Polynomial.map_X,Polynomial.map_one,
      Polynomial.map_sub,Polynomial.map_one] at hu
    convert dvd_sub hy (dvd_mul_of_dvd_right
      ((pow_dvd_pow _ (by decide : 8≤14)).trans hu) (C (π f.u))) using 1
    ring
  obtain ⟨k,hk,hk0⟩ := f.ratio
  have he' : c.B^2-p.P*p.Q=C f.b*(f.J+C k*p.K) := by
    have hr := p.product
    simp only [hk,map_mul] at hr
    linear_combination f.lower+hr
  obtain ⟨q,hx',hy'⟩ := coupled (n:=4) (by decide) f.hb p.monicP p.monicQ
    p.redP p.redQ f.octic c.prog.degB c.prog.topB he'
  rw [Polynomial.map_add,Polynomial.map_mul,Polynomial.map_C,hk0,map_zero,zero_mul,add_zero]
    at hx' hy'
  exact ⟨⟨p,q,h1,h2,hx',hy'⟩⟩

end MF01.LastGate.ContactLift.Ends.Twins
