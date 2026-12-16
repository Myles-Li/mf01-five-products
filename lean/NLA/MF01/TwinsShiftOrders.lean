import NLA.MF01.TwinsShiftMatrix

/-! Read the full matrix at any common divisor. No relative order of
the odd coefficients and the original scale is assumed. -/
open Polynomial IsLocalRing
namespace MF01.LastGate.ContactLift.Ends.Twins
open Zoom
variable {V : ValuationSubring AlgClosureReal} {c : IntegralUnit V 12 14}
local notation "π" => residue V
variable {f : Frame c} {g : Blocks f} {r : Roots g}
variable {z : Chart r} {H j : ResidueField V} {I Z Q : V[X]} {w : V}
variable {b : ResidueField V}

variable {a s t k : V} {P U : V[X]} {x y v u : ResidueField V}
variable [CharP (ResidueField V) 13]

lemma ShiftPair.estimate (h : ShiftPair z a P U)
    (hl : HighCenter (z.P.map π) (z.U.map π) H 0 b)
    (h5 : AtOrder s (P.coeff 5) x) (h3 : AtOrder s (P.coeff 3) y)
    (h1 : AtOrder s (P.coeff 1) v) :
    AtOrder s (13*a^5) (2*(8*b^2*x+7*b*y+v)/b) ∧ s∣(P^2).coeff 11 ∧ s∣(P^2).coeff 13 := by
  obtain ⟨_,_,r9,r11,r13⟩ := h.rows
  obtain ⟨_,_,hp,hq,_⟩ := h.axis_map hl
  obtain ⟨f,hf,hf'⟩ := h5
  obtain ⟨g,hg,hg'⟩ := h3
  obtain ⟨j,hj,hj'⟩ := h1
  have h9 : AtOrder s ((P^2).coeff 9) (2*(8*b^2*x+7*b*y+v)) := by
    refine ⟨2*(P.coeff 4*f+P.coeff 6*g+j),by rw [r9,hf,hg,hj];ring,?_⟩
    simp only [map_add,map_mul,map_ofNat,hp,hq,hf',hg',hj']
  have he : s∣(P^2).coeff 11 := ⟨2*(P.coeff 6*f+g),by rw [r11,hf,hg];ring⟩
  have hu : s∣(P^2).coeff 13 := ⟨2*f,by rw [r13,hf];ring⟩
  have hh := h.band.estimate h.small (hl.axis_fourteen.trans_ne hl.live) h9 he hu
  rw [hl.axis_fourteen] at hh
  exact ⟨hh,he,hu⟩

theorem ShiftPair.matrix (h : ShiftPair z a P U)
    (e : Initial z H 0) (hl : HighCenter (z.P.map π) (z.U.map π) H 0 b)
    (lo : LeftOrders z H Q u) (hs : s≠0) (ht : z.t=s*k)
    (h5 : AtOrder s (P.coeff 5) x) (h3 : AtOrder s (P.coeff 3) y)
    (h1 : AtOrder s (P.coeff 1) v) : ShiftMatrix b u (π k) x y v := by
  have h7 : AtOrder z.t ((z.P^2).coeff 7) (H*10) := e.nextL
  have hr := h7.change ht
  obtain ⟨hA,hB,hC⟩ := h.estimate hl h5 h3 h1
  obtain ⟨⟨m,hm,hm'⟩,⟨n,hn,hn'⟩⟩ := h.band.orders h.small hA.dvd hr.dvd hB hC
  obtain ⟨h0,h2,h4,h6,hu⟩ := h.axis_map hl
  obtain ⟨r5,r7,_⟩ := h.rows
  obtain ⟨f,hf,hf'⟩ := h5
  obtain ⟨g,hg,hg'⟩ := h3
  obtain ⟨j,hj,hj'⟩ := h1
  have hd := lo.lower.change ht
  rw [Chart.leftTwo,hl.lower] at hd
  have ho := lo.upper.change ht
  have ha : oddOffset H (z.P.map π) (z.U.map π)=11*b^6 := by
    obtain ⟨p6,p4,p2,p0,_,_,_,_,_,u3,_⟩ := hl.zero_read.even_full
    have h4' := hl.zero_read.even_low.squares.2
    rw [oddOffset,h4',p4,p0,p2,u3]
    linear_combination -4147*b^6*(Outer.thirteen (R:=ResidueField V))
  rw [ha] at ho
  rw [hl.upper] at hr
  rw [hf,hg,hj] at r5 r7
  constructor
  · convert AtOrder.unique (x:=(z.U^2-z.P).coeff 3) (μ:=s)
      (a:=10*b*x-y) (b:=π k*(4*(7*b^3)-12*u^3)) ?_ hd hs using 1
    · ring
    refine ⟨U.coeff 2*f-g,by rw [h.lower_rows.2,hf,hg];ring,?_⟩
    rw [map_sub,map_mul,hu,hf',hg']
  · have hu : AtOrder s ((z.P^2).coeff 7) (2*(9*b^3*x+8*b^2*y+7*b*v)) := by
      refine ⟨2*(P.coeff 2*f+P.coeff 4*g+P.coeff 6*j)-m,?_,?_⟩
      · linear_combination r7-hm
      simp only [map_add,map_mul,map_sub,map_ofNat,h2,h4,h6,hf',hg',hj',hm',sub_zero]
    linear_combination hu.unique hr hs
  have ht' : AtOrder s (oddResponse z.P z.U) (4*(9*b^4*x+9*b^3*y+8*b^2*v)) := by
    refine ⟨4*(P.coeff 0*f+P.coeff 2*g+P.coeff 4*j)-2*n,?_,?_⟩
    · rw [oddResponse,h.shiftU]
      linear_combination 2*r5-2*hn
    simp only [map_add,map_mul,map_sub,map_ofNat,h0,h2,h4,hf',hg',hj',hn',mul_zero,sub_zero]
  exact ht'.unique ho hs

end MF01.LastGate.ContactLift.Ends.Twins
