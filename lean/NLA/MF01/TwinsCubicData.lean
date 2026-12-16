import NLA.MF01.TwinsNear

/-! The cubic rows and the nearby lower coefficients on the two sides. -/
open Polynomial IsLocalRing
namespace MF01.LastGate.ContactLift.Ends.Twins
open Zoom
variable {V : ValuationSubring AlgClosureReal} {c : IntegralUnit V 12 14}
local notation "π" => residue V
variable {f : Frame c} {g : Blocks f} {r : Roots g}
variable {z : Chart r} {H j : ResidueField V} {I Z Q : V[X]} {w : V}
variable {x : ResidueField V} {L : V[X]}
variable {a β η : V}


structure CubicData (z : Chart r) (x : ResidueField V) (a : V) : Prop where
  left : ∃ u v : V, z.U.coeff 3=z.t*u ∧ (z.P^2).coeff 3=4*a^13+z.t*v ∧
    π v-3*x^12*π u=3*x^14
  right : ∃ k : V, (z.Q^2).coeff 3=a^13+z.t^2*k
  left2 : π ((z.P^2).coeff 2)=11*x^14
  right2 : π ((z.Q^2).coeff 2)=x^14
  u2 : π (z.U.coeff 2)=6*x^2
  w2 : π (z.W.coeff 2)=6*x^2
  w3 : π (z.W.coeff 3)=10*x
  p7 : π (z.P.coeff 7)=0
  q7 : π (z.Q.coeff 7)=7*x

variable [CharP (ResidueField V) 13]

theorem Single.cubic_data (s : Single z j I w x L) (h : OneTest z H j I Z Q w)
    (d : RamifiedData z x a β η) (hj : j≠0) : CubicData z x a := by
  have hn := s.near h d hj
  obtain ⟨u,v,hu,hv,hc,h2⟩ := hn.extract (s.left_rows h d)
  rw [d.lift] at hc h2
  obtain ⟨U,N,u',v',y,z₀,hs⟩ := d.full
  have hw := d.lower.1
  rw [C_dvd_iff_dvd_coeff] at hw
  have hw' (i : ℕ) : π (z.W.coeff i)=π ((baseW a).coeff i) := by
    obtain ⟨k,hk⟩ := hw i
    rw [coeff_sub] at hk
    apply sub_eq_zero.mp
    rw [← map_sub,hk,map_mul,z.small,zero_mul]
  refine ⟨⟨u,v,hu,hv,hc⟩,hs.cubic_close z.fitQ.degree z.fitQ.top,?_,?_,h2,?_,?_,?_,?_⟩
  · rw [← coeff_map,Polynomial.map_pow,hn.initial,d.lift,sq,conv_n]
    norm_num [Finset.sum_range_succ,baseP,coeff_pack]
    linear_combination -x^14*(Outer.thirteen (R:=ResidueField V))
  · have hh := coeff_dvd_sub s.right.octic (by decide : 8<10)
    rw [coeff_reflect,revAt_le (by decide : 8≤8),coeff_map,two,quad_coeff] at hh
    norm_num [Finset.sum_range_succ,Nat.choose] at hh
    have hz := (residue_eq_zero_iff _).mpr hh
    rw [sq,conv_n]
    norm_num [Finset.sum_range_succ,hz,right_first s.right];ring
  · rw [hw'];norm_num [baseW,coeff_pack,d.lift,map_ofNat]
  · rw [hw'];norm_num [baseW,coeff_pack,d.lift,map_ofNat]
  · rw [← coeff_map,hn.initial];norm_num [baseP,coeff_pack]
  rw [← coeff_map];exact s.right.linear_top.1

end MF01.LastGate.ContactLift.Ends.Twins
