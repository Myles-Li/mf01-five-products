import NLA.MF01.TwinsDeepValue

/-! After cancelling the fifth row, the sixth row forces both residual
cubics to vanish individually. -/
open Polynomial IsLocalRing
namespace MF01.LastGate.ContactLift.Ends.Twins
open Zoom
variable {V : ValuationSubring AlgClosureReal} {c : IntegralUnit V 12 14}
local notation "π" => residue V
variable {f : Frame c} {g : Blocks f} {r : Roots g}
variable {z : Chart r} {H j : ResidueField V} {I Z Q : V[X]} {w : V}
variable {b : ResidueField V}

variable [CharP (ResidueField V) 13]

lemma Common.deep_sixth {A E K : Row → V} {t l : V} {x y : ResidueField V}
    (h : Common A E K 1 1) (ht : t≠0) (ha : AtOrder t (tilt l A .fifth) x)
    (he : t∣tilt l E .fifth) (hq : AtOrder t (tilt l K .fifth) y)
    (hx : x≠0) (hy : y≠0) (hA : π (A .sixth)=0) (hK : π (K .sixth)=0) :
    π (E .sixth)=0 := by
  obtain ⟨a,ha,ha'⟩ := ha
  obtain ⟨b,hb⟩ := he
  obtain ⟨c,hc,hc'⟩ := hq
  obtain ⟨u,v,hu,hv⟩ := h
  have h5 : (⟨a,b,c⟩ : Quad V).atPair u v=0 := by
    apply mul_left_cancel₀ ht
    unfold Quad.atPair
    simp only [tilt] at ha hb hc
    linear_combination hv .fifth-3*l*hv .sixth-u^2*ha+2*u*v*hb-v^2*hc
  have h6 : (⟨A .sixth,E .sixth,K .sixth⟩ : Quad V).atPair u v=0 := by
    simpa only [Quad.atPair,one_mul] using hv .sixth
  have hh := congrArg π (resultant_zero hu h5 h6)
  simp only [resultant2,map_sub,map_mul,map_pow,map_ofNat,map_zero,hA,hK,ha',hc',
    mul_zero,sub_zero,zero_sub,zero_pow (by decide : (2:ℕ)≠0),neg_eq_zero] at hh
  have h4 : (4:ResidueField V)≠0 := by
    rw [show (4:ResidueField V)=2^2 by norm_num];exact pow_ne_zero _ two_unit13
  by_contra hn
  exact mul_ne_zero (mul_ne_zero h4 (mul_ne_zero hx hn))
    (neg_ne_zero.mpr (mul_ne_zero hy hn)) hh

theorem Measured.deep_result {l m : V} {T : V[X]} {x y : ResidueField V}
    (h : Measured z H j I Z Q w) (hj : j=0) (a : Basis z.t c.B l m T)
    (ha : AtOrder z.t (tilt l (project c.B z.J) .fifth) x)
    (hb : z.t^2∣transverse l (project c.B z.J))
    (hq : AtOrder z.t (tilt l (project c.B Q) .fifth) y)
    (hr : z.t^2∣transverse l (project c.B Q))
    (hx : x≠0) (hy : y≠0) :
    z.rhoL=0 ∧ z.rhoR=0 ∧ AtOrder z.t w 0 := by
  have hl := (a.linear_zero (z:=z)).1
  have hw : π w=0 := by
    have he := ((h.common.transverse_test z.live z.small ha hb hq hr).resolve_left hx).resolve_left hy
    rw [h.full.middle_transverse hl] at he
    have h4 : (4:ResidueField V)≠0 := by
      rw [show (4:ResidueField V)=2^2 by norm_num];exact pow_ne_zero _ two_unit13
    exact (mul_eq_zero.mp he).resolve_left h4
  obtain ⟨h6,h5,_⟩ := border_rows f.octic h.full.image (natDegree_map_le.trans h.full.degree) h.full.row
  have hf : π (tilt l (project c.B Z) .fifth)=0 := by
    rw [tilt,map_sub,map_mul,map_mul,map_ofNat,hl,Quarter.project_map,Quarter.project_map]
    rw [hw] at h5
    linear_combination h5
  have he := h.common.deep_transverse z.live z.small ha hb hq hr hx hy hf
  obtain ⟨L,R,hLR⟩ := h.middle_jets
  obtain ⟨k,hk⟩ := a.linear
  obtain ⟨hd,hf'⟩ := hLR.late h.full.degree z.small hk a.exact7 hw he
  have hJ : π (project c.B z.J .sixth)=0 := by
    rw [project,rem8,coeff_eq_zero_of_natDegree_lt (z.degreeJ.trans_lt (by decide : 6<8)),
      map_zero,zero_mul,sub_zero,h.toInitial.sixthJ,hj]
  have hQ : π (project c.B Q .sixth)=0 := by
    rw [Quarter.project_map,h.smallQ];simp [project,rem8]
  have hz := h.common.deep_sixth z.live ha hf' hq hx hy hJ hQ
  rw [Quarter.project_map,h6,hw,mul_zero,sub_zero,neg_eq_zero] at hz
  exact ⟨hz,by simpa [hw,hz] using h.full.row,hd⟩

end MF01.LastGate.ContactLift.Ends.Twins
