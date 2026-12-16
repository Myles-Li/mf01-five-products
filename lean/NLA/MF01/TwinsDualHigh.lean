import NLA.MF01.TwinsAtOrder

/-! Simultaneous normalized high coefficients at both endpoints
in every profile with H zero. The scale is not assumed comparable to 13. -/
open Polynomial IsLocalRing
namespace MF01.LastGate.ContactLift.Ends.Twins
open Zoom
variable {V : ValuationSubring AlgClosureReal} {c : IntegralUnit V 12 14}
local notation "π" => residue V
variable {f : Frame c} {g : Blocks f} {r : Roots g}
variable {z : Chart r} {H j : ResidueField V} {I Z Q : V[X]} {w : V}
variable {μ u k b α : V} {L M N : V[X]}


structure DualHigh (z : Chart r) (I : V[X]) (μ u k b : V) (L : V[X]) : Prop
    extends JointScale z I μ u k b L where
  slope : π b=π u*((z.P.map π)^2).coeff 4
  head : L.map π=(X-1)^2*(C (π k)*X^2+C (π b))
  upper : μ∣z.a
  left5 : AtOrder μ (z.t*(z.P^2).coeff 5) (-3*π b)
  left6 : AtOrder μ ((z.P^2).coeff 6) (π k+3*π b)
  left7 : AtOrder (z.t*μ) ((z.P^2).coeff 7) (-3*π k-π b)
  right5 : μ∣(z.Q^2).coeff 5
  right6 : AtOrder μ ((z.Q^2).coeff 6) (π k+π b)
  right7 : AtOrder (z.t*μ) ((z.Q^2).coeff 7) (3*π k+π b)

variable [CharP (ResidueField V) 13]

theorem JointScale.high (s : JointScale z I μ u k b L) (h : Chart.Layer z I Z w) :
    DualHigh z I μ u k b L := by
  obtain ⟨α,ha,hl,hr⟩ := s.links h
  have hn : (taylor 1 (C z.a*r.upper.D)).natDegree<8 := by
    rw [natDegree_taylor];exact (natDegree_C_mul_le _ _).trans_lt r.upper.degD
  have he : taylor 1 (C z.a*r.upper.D)=C μ*taylor 1 (C α*r.upper.D) := by
    rw [ha,map_mul C,mul_assoc,taylor_mul,taylor_C]
  have hf : C z.a*r.upper.T=C μ*(C α*r.upper.T) := by rw [ha,map_mul,mul_assoc]
  have h11 : IsUnit (11:V) := by
    apply (residue_ne_zero_iff_isUnit _).mp
    rw [map_ofNat]
    exact_mod_cast (show ((11:ℕ):ResidueField V)≠0 from fun hz => (by decide : ¬13∣11)
      ((CharP.cast_eq_zero_iff _ 13 11).mp hz))
  obtain ⟨v,hv,h5⟩ := z.highR.fifth_at z.fitQ.degree z.fitQ.top hn h11 s.live he
  have h5' : (taylor 1 (C (π α)*r.upper.D.map π)).coeff 5=0 := by
    rw [← Polynomial.map_C,← Polynomial.map_mul,← map_one π,← map_taylor,coeff_map,h5,
      map_mul,z.small,zero_mul]
  have hb := joint_slope hr h5' s.leading
  have ht : L.map π=(X-1)^2*(C (π k)*X^2+C (π b)) := by rw [s.leading,← hb];ring
  obtain ⟨e5,e6,e7,f6,f7⟩ := joint_high hl hr ht
  obtain ⟨l5,l6,l7⟩ := z.highL.orders (by decide) hf
  obtain ⟨_,r6,r7⟩ := z.highR.orders (by decide) he
  simp only [← coeff_map,Polynomial.map_mul,Polynomial.map_C,e5,e6,e7] at l5 l6 l7
  simp only [← coeff_map,map_taylor,map_one,Polynomial.map_mul,Polynomial.map_C,f6,f7] at r6 r7
  exact ⟨s,hb,ht,⟨α,ha⟩,l5,l6,l7,⟨v,hv⟩,r6,r7⟩

end MF01.LastGate.ContactLift.Ends.Twins
