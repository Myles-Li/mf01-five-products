import NLA.MF01.TwinsRatio

/-! The doubled first minor has a particularly simple value in
character thirteen. It detects the normalized difference of values. -/
open Polynomial IsLocalRing
namespace MF01.LastGate.ContactLift.Ends.Twins
open Zoom
variable {V : ValuationSubring AlgClosureReal} {c : IntegralUnit V 12 14}
local notation "π" => residue V
variable {f : Frame c} {g : Blocks f} {r : Roots g}


variable {z : Chart r} {H j : ResidueField V} {I Z Q : V[X]} {w : V}

lemma Initial.first_minor [CharP (ResidueField V) 13] (h : Initial z H j)
    (l : Chart.Layer z I Z w) :
    π (2*(project c.B z.J .sixth*project c.B Z .fifth-
      project c.B z.J .fifth*project c.B Z .sixth))=j*π w := by
  have hj : z.J.map π=C j*(X^3*(X-1)^3) := by
    rw [Chart.J,Polynomial.map_mul,Polynomial.map_C,h.lower]
  obtain ⟨h6,h5,_⟩ := axis_rows f.octic j
  obtain ⟨_,hz,_⟩ := border_rows f.octic l.image (natDegree_map_le.trans l.degree) l.row
  simp only [map_mul,map_ofNat,map_sub,Quarter.project_map,hj,h6]
  rw [h6] at h5
  linear_combination 2*j*hz-2*project (c.B.map π) (Z.map π) .sixth*h5-
    j*π w*(Outer.thirteen (R:=ResidueField V))

lemma Chart.Layer.refineQ [CharP (ResidueField V) 13] (l : Chart.Layer z I Z w)
    (h : Initial z H j) (hj : j≠0) (hw : π w≠0)
    (hh : I^2-C (z.h^2)*c.B=C z.t*Q)
    {q : V} {D : Row → V} (hq : q≠0) (he : ∀ i, project c.B Q i=q*D i) :
    ∃ s : V, ∀ i, D i=2*s*project c.B Z i-q*s^2*project c.B z.J i := by
  have hc : Common (project c.B z.J) (project c.B Z) D 1 q := by
    obtain ⟨u,v,hn,hr⟩ := l.conic hh
    refine ⟨u,v,hn,fun i => ?_⟩
    rw [one_mul,← he];exact hr i
  have hm := (residue_ne_zero_iff_isUnit _).mp
    ((h.first_minor l).trans_ne (mul_ne_zero hj hw))
  simpa only [one_mul] using hc.resolve one_ne_zero hq hm

end MF01.LastGate.ContactLift.Ends.Twins
