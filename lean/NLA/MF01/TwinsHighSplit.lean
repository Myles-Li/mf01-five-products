import NLA.MF01.TwinsTransverseTest

/-! With nonzero upper coefficient one of three scalar equalities must
hold between the profiles. All three can be tested in the residue field. -/
open Polynomial IsLocalRing
namespace MF01.LastGate.ContactLift.Ends.Twins
open Zoom
variable {V : ValuationSubring AlgClosureReal} {c : IntegralUnit V 12 14}
local notation "π" => residue V
variable {f : Frame c} {g : Blocks f} {r : Roots g}
variable {z : Chart r} {H j : ResidueField V} {I Z Q : V[X]} {w : V}
variable {b : ResidueField V}

variable {x y : V} {P U : (ResidueField V)[X]}

noncomputable def highEntry {F : Type*} [Field F] (H : F) (P U : F[X]) :=
  8*(P^2).coeff 4-3*H*(4*U.coeff 2+(U.coeff 3)^2)

lemma Values.entry (e : Values z.t I P U H x y) (h5 : 2*(P^2).coeff 5=3*U.coeff 3*H) :
    4*(squareJet H (π x) (π y) U).coeff 2=H*highEntry H P U := by
  have he : 2*π y=U.coeff 3*H := by linear_combination h5-2*e.fifth
  rw [squareJet,coeff_sub,coeff_C_mul,sq,conv_n]
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,Nat.reduceSub,coeff_add,coeff_C_mul,coeff_X_pow,coeff_X,coeff_C]
  norm_num
  unfold highEntry
  linear_combination (2*π y-3*U.coeff 3*H)*he-8*H*e.fourth

def HighSplit (z : Chart r) (H : ResidueField V) : Prop :=
  z.leftTwo=innerTwo z.Q z.W ∨
  highEntry H (z.P.map π) (z.U.map π)=highEntry H (z.Q.map π) (z.W.map π) ∨
  z.rhoL+z.rhoR=0

theorem Measured.high_split [CharP (ResidueField V) 13]
    (h : Measured z H j I Z Q w) (hn : H≠0) : HighSplit z H := by
  have hj := (mul_eq_zero.mp h.separate).resolve_left hn
  obtain ⟨l,m,T,hb⟩ := z.basis
  obtain ⟨k,hk,_,ha,hc⟩ := h.toInitial.first_transverse hb
  obtain ⟨x,y,u,v,hv⟩ := h.endpoints
  obtain ⟨L,R,hj',hL,hR⟩ := h.square_jets hv
  obtain ⟨hq,hr⟩ := hj'.transverse_read h.square_degree z.small hk hb.exact7
  have hz : π (Q.coeff 6)=0 := by rw [← coeff_map,h.smallQ,coeff_zero]
  rw [hj,mul_zero,sub_zero] at ha
  rw [hz,mul_zero,sub_zero] at hq
  rcases h.common.transverse_test z.live z.small ha hc.dvd hq hr.dvd with h1|h2|h3
  · exact .inl (sub_eq_zero.mp h1).symm
  · right;left
    have hl := h.highL
    have ht := h.highR
    rw [Chart.l,← coeff_map,Polynomial.map_pow] at hl
    rw [Chart.q,← coeff_map,Polynomial.map_pow] at ht
    rw [← coeff_map,← coeff_map,hL,hR] at h2
    apply mul_left_cancel₀ hn
    rw [← hv.left.entry hl,← hv.right.entry ht,sub_eq_zero.mp h2]
  right;right
  rw [h.full.middle_transverse (hb.linear_zero (z:=z)).1] at h3
  linear_combination h.full.row-5*h3

end MF01.LastGate.ContactLift.Ends.Twins
