import NLA.MF01.TwinsNoCancel

/-! In the late branch a visible lower error and a nonzero fourth
coefficient on the left force the endpoint value to have weight
exactly thirteen. The last parameter is then a small integral scalar. -/
open Polynomial IsLocalRing
namespace MF01.LastGate.ContactLift.Ends.Twins
open Zoom
variable {V : ValuationSubring AlgClosureReal} {c : IntegralUnit V 12 14}
local notation "π" => residue V
variable {f : Frame c} {g : Blocks f} {r : Roots g}


variable {z : Chart r} {H j : ResidueField V} {I Z Q : V[X]} {w : V}

lemma Depth.parameter (h : Depth z H j I Z Q w) (hj : j≠0) (hw : π w≠0) :
    ∃ s : V, π s=0 ∧ ∀ i, project c.B Q i=s*(2*project c.B Z i-s*project c.B z.J i) := by
  obtain ⟨s,hs⟩ := h.forced hj hw 1 (project c.B Q) one_ne_zero (fun _ => (one_mul _).symm)
  refine ⟨s,?_,fun i => by linear_combination hs i⟩
  have hz (i : Row) : π (project c.B Q i)=0 := by
    rw [Quarter.project_map,h.smallQ];cases i <;> simp [project,rem8]
  have he : s*(2*(project c.B z.J .sixth*project c.B Z .fifth-
      project c.B z.J .fifth*project c.B Z .sixth))=
      project c.B z.J .sixth*project c.B Q .fifth-project c.B z.J .fifth*project c.B Q .sixth := by
    rw [hs,hs];ring
  have hu := congrArg π he
  rw [map_mul,h.minor,map_sub,map_mul,map_mul,hz,hz,mul_zero,mul_zero,sub_zero] at hu
  exact (mul_eq_zero.mp hu).resolve_right (mul_ne_zero hj hw)

variable [CharP (ResidueField V) 13]

lemma Depth.visible (h : Depth z H j I Z Q w) (hj : j≠0)
    (h4 : ((z.P.map π)^2).coeff 4≠0) : π w≠0 := by
  have hh := (mul_eq_zero.mp h.separate).resolve_right hj
  obtain ⟨_,hl⟩ := h.cases hh
  subst H
  have h5 := h.highL
  rw [Chart.l,← coeff_map,Polynomial.map_pow,mul_zero] at h5
  have hn : z.rhoL+z.rhoR≠0 := separate_cubics h.left h.right hj
    ((mul_eq_zero.mp h5).resolve_left two_unit13) h4 hl
  intro he
  have hr := h.full.row
  rw [he,mul_zero,add_zero] at hr
  exact hn hr

structure Forced (z : Chart r) (H j : ResidueField V) (I Z Q : V[X]) (w : V) : Prop
    extends Depth z H j I Z Q w where
  live_value : j≠0 → ((z.P.map π)^2).coeff 4≠0 → π w≠0
  parameter : j≠0 → π w≠0 → ∃ s : V, π s=0 ∧
    ∀ i, project c.B Q i=s*(2*project c.B Z i-s*project c.B z.J i)

def ForcedPairs (c : IntegralUnit V 12 14) : Prop :=
  ∃ (f : Frame c) (g : Blocks f) (r : Roots g) (z : Chart r)
    (H j : ResidueField V) (I Z Q : V[X]) (w : V), Forced z H j I Z Q w

theorem forced_pairs (h : DeepPairs c) : ForcedPairs c := by
  obtain ⟨f,g,r,z,H,j,I,Z,Q,w,hh⟩ := h
  exact ⟨f,g,r,z,H,j,I,Z,Q,w,hh,hh.visible,hh.parameter⟩

end MF01.LastGate.ContactLift.Ends.Twins
