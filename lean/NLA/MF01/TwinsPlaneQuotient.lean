import NLA.MF01.TwinsPlaneScale

/-! Recover the first correction to the square for either even input.
The two scales need not be distinct. -/
open Polynomial IsLocalRing
namespace MF01.LastGate.ContactLift.Ends.Twins
open Zoom
variable {V : ValuationSubring AlgClosureReal} {c : IntegralUnit V 12 14}
local notation "π" => residue V
variable {f : Frame c} {g : Blocks f} {r : Roots g}
variable {z : Chart r} {H j : ResidueField V} {I Z Q : V[X]} {w : V}
variable {b : ResidueField V}

variable [CharP (ResidueField V) 13]

lemma Recovered.small_cubic (h : Recovered z H j I Z Q w) (hH : H=0)
    (h4 : (((z.P.map π)^2).coeff 4)≠0) : z.t∣z.U.coeff 3 := by
  obtain ⟨_,_,b,d,hd,hb,hr⟩ := h.even_form hH h4
  have hn : π (oddDet z.P)≠0 := by
    have he : π (oddDet z.P)=oddDet (z.P.map π) := by
      simp only [oddDet,odd55,odd57,odd75,odd77,map_mul,map_pow,map_add,map_sub,map_ofNat,coeff_map]
    exact he.trans_ne (hr.even_relation hd hb).1
  have h9 := z.exactL 9 (by decide) (by decide)
  have h11 := z.exactL 11 (by decide) (by decide)
  obtain ⟨e5,e7⟩ := odd_system z.fitP.degree z.fitP.top h9 h11
  obtain ⟨h3,hu⟩ := odd_cubic z.fitP.degree z.fitP.top h9 h11 z.fitU.degree z.fitU.top z.stepL
  have he := (cubic_identity e5 e7 h3 hu).2
  have h2 := unit_two V (by decide : 2<13)
  have hD : IsUnit (4*oddDet z.P) := by
    rw [show (4:V)=2*2 by norm_num]
    exact (h2.mul h2).mul ((residue_ne_zero_iff_isUnit _).mp hn)
  obtain ⟨v,hv⟩ := hD.exists_right_inv
  have a := h.at_scale hH h4
  obtain ⟨x,hx,_⟩ := a.five
  obtain ⟨y,hy,_⟩ := a.seven
  rw [hx,hy] at he
  exact ⟨v*(-odd75 z.P*x+odd55 z.P*y),by linear_combination v*he-z.U.coeff 3*hv⟩

lemma Recovered.left_linear (h : Recovered z H j I Z Q w) (hH : H=0)
    (h4 : (((z.P.map π)^2).coeff 4)≠0) : AtOrder (z.t^2) (I.coeff 1) (-2*(((z.P.map π)^2).coeff 4)) := by
  obtain ⟨x,y,u,v,e⟩ := h.endpoints
  obtain ⟨r,hr,hr'⟩ := (h.read_left hH e).five
  obtain ⟨k,hk,hk'⟩ := (h.at_scale hH h4).five
  obtain ⟨d,hd⟩ := h.small_cubic hH h4
  have hi := e.left.second.trans hH
  rw [hk,hd] at hr
  refine ⟨k-d*I.coeff 2-r,?_,?_⟩
  · rw [e.left.linear];linear_combination -z.t*hr
  rw [map_sub,map_sub,map_mul,hi,mul_zero,hk',hr']
  linear_combination -(((z.P.map π)^2).coeff 4)*(Outer.thirteen (R:=ResidueField V))

lemma AffineData.correction {l m g₀ e d : V} {T : V[X]}
    (a : AffineData z I l m T g₀ e d) (hu : z.t∣z.U.coeff 3)
    (hy : AtOrder (z.t^2) (I.coeff 1) (-2*(((z.P.map π)^2).coeff 4))) :
    ∃ L F : V[X], c.B=L^4+C (z.t^2)*T ∧ L.map π=X*(X-1) ∧
      I=C z.h*L^2+C (z.t^2)*F ∧ F.map π=C (((z.P.map π)^2).coeff 4)*(X-1)^2 := by
  obtain ⟨u,hm⟩ := a.basis.small_constant hu
  obtain ⟨hl,hm'⟩ := a.basis.linear_zero (z:=z)
  obtain ⟨v,hv⟩ := ((residue_ne_zero_iff_isUnit _).mp
    (hl.trans_ne (neg_ne_zero.mpr one_ne_zero))).exists_right_inv
  obtain ⟨y,hy,hy'⟩ := hy
  rw [(base_values a.shape).2.1,hm] at hy
  let b₀ := v*(y-2*z.h*l*u-e)
  have hb : g₀=z.t^2*b₀ := by
    unfold b₀;linear_combination v*hy-g₀*hv
  have hb' : π b₀=(((z.P.map π)^2).coeff 4) := by
    apply mul_left_cancel₀ (hl.trans_ne (neg_ne_zero.mpr one_ne_zero) : π l≠0)
    unfold b₀
    rw [map_mul,← mul_assoc,← map_mul,hv,map_one,one_mul,map_sub,map_sub,hy',a.slope]
    simp only [map_mul,a.small,hl];ring
  have hL : (quadBase l m).map π=X*(X-1) := by
    simp only [quadBase,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_C,
      Polynomial.map_pow,Polynomial.map_X,hl,hm',map_neg,map_one,map_zero];ring
  refine ⟨quadBase l m,C b₀*quadBase l m+C e*X+C d,a.basis.octic,hL,?_,?_⟩
  · rw [a.shape,hb];simp only [map_mul];ring
  simp only [Polynomial.map_add,Polynomial.map_mul,Polynomial.map_C,Polynomial.map_X,
    hL,hb',a.slope,a.constant,map_neg];ring

end MF01.LastGate.ContactLift.Ends.Twins
