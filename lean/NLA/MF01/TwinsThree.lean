import NLA.MF01.TwinsTilt

/-! Write the program's last three rows in the adapted quadratic
basis. The two transverse entries at the marked layer are w and 2w. -/
open Polynomial IsLocalRing
namespace MF01.LastGate.ContactLift.Ends.Twins
open Zoom
variable {V : ValuationSubring AlgClosureReal} {c : IntegralUnit V 12 14}
local notation "π" => residue V
variable {f : Frame c} {g : Blocks f} {r : Roots g}
variable {z : Chart r} {H j : ResidueField V} {I Z Q : V[X]} {w : V}


variable {l m b e d s : V} {T : V[X]}

noncomputable def arrow (B J Z : V[X]) (s l : V) : Row → V :=
  tilt l (fun i => 2*project B Z i-s*project B J i)

lemma Basis.linear_zero (a : Basis z.t c.B l m T) : π l= -1 ∧ π m=0 := by
  obtain ⟨u,hu⟩ := a.linear
  obtain ⟨v,hv⟩ := a.constant
  rw [hu,hv];simp [z.small]

lemma Chart.Layer.arrow_read [CharP (ResidueField V) 13] (a : Chart.Layer z I Z w)
    (hb : Basis z.t c.B l m T) (hs : π s=0) :
    let A := arrow c.B z.J Z s l
    π (A .sixth)=2*(-z.rhoL-10*π w) ∧
    π (A .fifth)=π w ∧ π (A .skew)=2*π w := by
  obtain ⟨h6,h5,h3⟩ := border_rows f.octic a.image (natDegree_map_le.trans a.degree) a.row
  have hl := hb.linear_zero (z:=z)
  simp only [arrow,tilt,map_add,map_sub,map_mul,map_ofNat,map_pow,hs,zero_mul,sub_zero,
    Quarter.project_map,hl.1]
  refine ⟨by rw [h6],?_,?_⟩
  · linear_combination 2*h5-π w*(Outer.thirteen (R:=ResidueField V))
  linear_combination 2*h3+6*π w*(Outer.thirteen (R:=ResidueField V))

structure Three (t l m h b e s : V) (A R : Row → V) : Prop where
  sixth : 2*h*b=t*s*A .sixth+h^2*t^2*R .sixth
  fifth : 2*h*(t^2*e)=t*s*A .fifth+h^2*t^2*R .fifth
  skew : 2*(t^2*e)*((4*m-6*l^2)*h+2*b)=t*s*A .skew+h^2*t^2*R .skew

lemma AffineData.three (a : AffineData z I l m T b e d)
    (hq : I^2-C (z.h^2)*c.B=C z.t*Q)
    (hs : ∀ i, project c.B Q i=s*(2*project c.B Z i-s*project c.B z.J i)) :
    Three z.t l m z.h b e s (arrow c.B z.J Z s l) (tilt l (project c.B T)) := by
  let D := quadBase l m
  let L := project c.B (I^2-C (z.h^2)*D^4)
  have hu : I^2-C (z.h^2)*D^4=C z.t*Q+C (z.h^2*z.t^2)*T := by
    unfold D;rw [map_mul]
    linear_combination hq+C (z.h^2)*a.basis.octic
  have he (i : Row) : L i=z.t*s*(2*project c.B Z i-s*project c.B z.J i)+
      z.h^2*z.t^2*project c.B T i := by
    unfold L;rw [hu,pr_add,Quarter.project_scale,Quarter.project_scale,hs];ring
  have ht (i : Row) : tilt l L i=z.t*s*arrow c.B z.J Z s l i+
      z.h^2*z.t^2*tilt l (project c.B T) i :=
    tilt_add (x:=fun i => 2*project c.B Z i-s*project c.B z.J i) (y:=project c.B T) he l i
  obtain ⟨h6,h5,h3⟩ := base_rows a.basis.exact7 a.shape
  exact ⟨h6.symm.trans (ht .sixth),h5.symm.trans (ht .fifth),h3.symm.trans (ht .skew)⟩

end MF01.LastGate.ContactLift.Ends.Twins
