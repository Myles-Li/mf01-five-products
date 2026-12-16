import NLA.MF01.TwinsPureTail

/-! The leading four coefficients of the actual short remainder. -/
open Polynomial IsLocalRing
namespace MF01.LastGate.ContactLift.Ends.Twins
open Zoom
variable {V : ValuationSubring AlgClosureReal} {c : IntegralUnit V 12 14}
local notation "π" => residue V
variable {f : Frame c} {g : Blocks f} {r : Roots g}
variable {z : Chart r} {H j : ResidueField V} {I Z Q : V[X]} {w : V}
variable {b : ResidueField V}
variable {s v m p q : V} {P U : V[X]} {d : ResidueField V}

variable [CharP (ResidueField V) 13]

theorem PureInput.short_rem (a : PureInput z d) (n : Rezoom z I s v m p q P U) :
    let M := short z.P%ₘz.U
    π (M.coeff 0)=10*d^4 ∧ AtOrder z.t (M.coeff 1) (-d^4) ∧
    AtOrder (s^6) (M.coeff 2) (-(π v)^2*d^4) ∧
    AtOrder (z.t*s^6) (M.coeff 3) (9*(π v)^2*d^4) := by
  obtain ⟨e0,e1,e2,e3⟩ := short_low z.P z.U
  obtain ⟨_,_,_,h0,_,hu⟩ := a.base
  obtain ⟨x,hx,hx'⟩ := a.odd.2.2.2
  obtain ⟨y,hy,hy'⟩ := (a.even n).2
  obtain ⟨r,hr,hr'⟩ := a.third_fine n
  obtain ⟨⟨c,hc,hc'⟩,⟨b,hb,hb'⟩,⟨k,hk,hk'⟩⟩ := a.quartic n
  obtain ⟨ht,⟨l,hl,hl'⟩,⟨m,hm,hm'⟩,⟨u,hu₃,hu₃'⟩⟩ := a.tail n
  have hp := Outer.thirteen (R:=ResidueField V)
  have he : z.t^2=s^6*v^2 := by rw [n.balance.cube];ring
  let A := z.P.coeff 0
  let B := z.U.coeff 0
  let T := (shortQuot z.P z.U).coeff 0
  simp only [sq z.P,conv_n,Finset.sum_range_succ,Finset.sum_range_zero,Nat.reduceSub,
    zero_add,hx,hy,hr,hc,hb,hk,hl,hm,hu₃] at e0 e1 e2 e3
  refine ⟨?_,⟨2*A*x-(B*l+k*T),?_,?_⟩,
    ⟨2*A*y+v^2*x^2-(B*m+v^2*k*l+b*T),?_,?_⟩,
    ⟨2*(A*r+x*y)-(B*u+k*m+b*l+c*T),?_,?_⟩⟩
  · rw [e0,map_sub,map_mul,map_mul,h0,hu,ht]
    linear_combination 27*d^4*hp
  · unfold A B T;linear_combination e1
  · simp only [A,B,T,map_sub,map_add,map_mul,map_ofNat,h0,hu,ht,hx',hl',hk']
    linear_combination 29*d^4*hp
  · unfold A B T;linear_combination e2+(x^2-k*l)*he
  · simp only [A,B,T,map_sub,map_add,map_mul,map_pow,map_ofNat,h0,hu,ht,hx',hy',hm',hk',hl',hb']
    linear_combination 27*(π v)^2*d^4*hp
  · unfold A B T;linear_combination e3
  simp only [A,B,T,map_sub,map_add,map_mul,map_ofNat,h0,hu,ht,hr',hx',hy',hu₃',hk',hm',hb',hl',hc']
  linear_combination 6*(π v)^2*d^4*hp

end MF01.LastGate.ContactLift.Ends.Twins
