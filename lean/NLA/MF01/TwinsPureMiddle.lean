import NLA.MF01.TwinsPureJets

/-! The middle column comes from exactly two fixed vectors, uniformly
in the comparison between the cubic and fifth scales. -/
open Polynomial IsLocalRing
namespace MF01.LastGate.ContactLift.Ends.Twins
open Zoom
variable {V : ValuationSubring AlgClosureReal} {c : IntegralUnit V 12 14}
local notation "π" => residue V
variable {f : Frame c} {g : Blocks f} {r : Roots g}
variable {z : Chart r} {H j : ResidueField V} {I Z Q : V[X]} {w : V}
variable {b : ResidueField V}
variable {s v m p q : V} {P U : V[X]} {d : ResidueField V}

section
variable {F : Type*} [Field F] [CharP F 13] {J B : F[X]} {a e u : F}

theorem fine_projection (hb : B=X^4*(X-1)^4) (hd : J.natDegree≤6)
    (hl : X^4∣J-C a*(10-X-X^2+9*X^3)*(X-1)^16)
    (hr : (X-1)^4∣J+C u-C e*(X-1)^3*X^16) :
    project B J .sixth=6*a+7*e ∧ project B J .fifth=5*a+4*e ∧
    project B J .skew=11*a+3*e := by
  obtain ⟨h1,h2,h3⟩ := fine_left hl
  obtain ⟨g1,g2,g3⟩ := fine_right hr
  have h6 := sixth_sum hd
  obtain ⟨hφ,hψ⟩ := plane_sums B hd
  have h7 : B.coeff 7= -4 := by rw [hb];exact left_binomial.1
  have hx : project B J .sixth=J.coeff 6 := by
    rw [project,rem8,coeff_eq_zero_of_natDegree_lt (hd.trans_lt (by decide : 6<8)),
      map_zero,zero_mul,sub_zero]
  rw [← hx,h1,h2,h3,g1,g2,g3] at h6
  rw [phiRow,h1,h3,g1,g2,h7] at hφ
  rw [psiRow,h1,h2,h3,g1,g2] at hψ
  have hp := Outer.thirteen (R:=F)
  have hs : project B J .sixth=6*a+7*e := by
    apply mul_left_cancel₀ two_unit13
    linear_combination h6-(4*a+e)*hp
  have hf : project B J .fifth=5*a+4*e := by
    have h5 : (5:F)≠0 := by
      exact_mod_cast (show ((5:ℕ):F)≠0 from fun hz =>
        (by decide : ¬13∣5) ((CharP.cast_eq_zero_iff _ 13 5).mp hz))
    apply mul_left_cancel₀ h5
    linear_combination hψ-12*hs-(a+8*e)*hp
  refine ⟨hs,hf,?_⟩
  apply mul_left_cancel₀ two_unit13
  linear_combination hφ-24*hs-15*hf-(17*a+18*e)*hp
end

def MiddleColumn (B Z : V[X]) (μ : V) (a e : ResidueField V) : Prop :=
  ∃ E : V[X], Z=C μ*E ∧
    project (B.map π) (E.map π) .sixth=6*a+7*e ∧
    project (B.map π) (E.map π) .fifth=5*a+4*e ∧
    project (B.map π) (E.map π) .skew=11*a+3*e

theorem OuterPair.middle [CharP (ResidueField V) 13]
    (o : OuterPair z I Q s v m p q P U d) (h : Chart.Layer z I Z w) :
    MiddleColumn c.B Z (s^9*m^2) (π m*(π p)^3*d^4)
      ((π q)^2*rho (P.map π) (U.map π)) := by
  have n := o.narrow.toRezoom
  obtain ⟨D,hD,hd⟩ := o.input.left_lift n
  obtain ⟨R,hR,hr⟩ := n.right_lift
  obtain ⟨A,B,h1,h2⟩ := h.fine_cuts n hD hR
  have hm : m≠0 := fun hz => z.live (by rw [n.balance.fifth.1,hz,mul_zero,zero_mul])
  have hl := mul_ne_zero (pow_ne_zero 9 n.live) (pow_ne_zero 2 hm)
  obtain ⟨E,u,hE,_,hdeg,hx,hy⟩ := fine_scale r hl h.degree h1 h2
  have ht : π (s^3*v^2)=0 := by rw [map_mul,map_pow,n.small];ring
  simp only [Polynomial.map_mul,Polynomial.map_add,Polynomial.map_C,ht,map_zero,
    zero_mul,add_zero,hd,hr,g.redR,g.redL] at hx hy
  exact ⟨E,hE,fine_projection f.octic (natDegree_map_le.trans hdeg) hx hy⟩

end MF01.LastGate.ContactLift.Ends.Twins
