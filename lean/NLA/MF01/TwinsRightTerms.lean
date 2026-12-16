import NLA.MF01.TwinsJetImages

/-! The derivative at one vanishes after dividing by t.
The normalized value at one is retained for the middle column. -/
open Polynomial IsLocalRing
namespace MF01.LastGate.ContactLift.Ends.Twins
open Zoom
variable {V : ValuationSubring AlgClosureReal} {c : IntegralUnit V 12 14}
local notation "π" => residue V
variable {f : Frame c} {g : Blocks f} {r : Roots g}
variable {z : Chart r} {H j : ResidueField V} {I Z Q : V[X]} {w : V}
variable {x : ResidueField V} {L : V[X]}
variable {a β η : V}


variable [CharP (ResidueField V) 13]

lemma Single.right_terms (s : Single z j I w x L) (h : LastTest z H j I Z Q w)
    (d : RamifiedData z x a β η) (hj : j≠0) :
    ∃ u v : V, (taylor 1 L).coeff 0=z.t*u ∧ (taylor 1 L).coeff 1=z.t*v ∧
      π u=7*x^13 ∧ π v=0 := by
  obtain ⟨α,ha,_⟩ := h.full.divide_upper s.data.divide
  obtain ⟨R,hR⟩ := h.full.right_six s.data.divide ha
  obtain ⟨U,D,u,v,y,k,hd⟩ := d.full
  have he : taylor 1 (C z.a*r.upper.D)=C (z.t^2)*taylor 1 (C α*r.upper.D) := by
    rw [ha,map_mul C,mul_assoc,taylor_mul,taylor_C]
  obtain ⟨A,hA,ha'⟩ := z.highR.through_five he hd (s.read_cubic h hj)
  obtain ⟨N,hB,hN⟩ := s.correction
  have hb := congrArg (taylor (1:V)) hB
  rw [map_add,taylor_mul,taylor_pow,taylor_pow,map_sub,taylor_X,taylor_one,
    map_one,add_sub_cancel_right,taylor_mul,taylor_C,mul_comm ((X+1:V[X])^4)] at hb
  obtain ⟨p,q,hp,hq,hh⟩ := read_jet z.small hb hR hA
  have hn : (taylor 1 N).map π=C (10*x)*((X+1)^4*X^3) := by
    rw [map_taylor,map_one,hN,taylor_mul,taylor_C,taylor_mul,taylor_pow,taylor_pow,
      map_sub,taylor_X,taylor_one,map_one,add_sub_cancel_right]
  have hf : (taylor 1 g.L).map π=(X+1)^16 := by
    rw [map_taylor,map_one,g.redL,taylor_pow,taylor_X,map_one]
  obtain ⟨hL,h4,h5⟩ := s.right_images h
  obtain ⟨h4',h5'⟩ := right_sums x
  obtain ⟨hp',hq'⟩ := hh
  rw [ha',hf,hn,hL,coeff_sub,h4',h4] at hp'
  rw [ha',hf,hn,hL,coeff_sub,h5',h5] at hq'
  refine ⟨p,q,hp,hq,by linear_combination hp',?_⟩
  linear_combination hq'-4*hp'-9*x^13*(Outer.thirteen (R:=ResidueField V))

end MF01.LastGate.ContactLift.Ends.Twins
