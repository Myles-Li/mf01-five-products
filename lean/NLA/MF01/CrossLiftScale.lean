import NLA.MF01.CrossLiftMinor

/-! An exact divisibility statement for the projective parameter.
    The quadratic error is retained before reduction. -/
open Polynomial IsLocalRing
namespace MF01.LastGate.CrossLift
variable {V : ValuationSubring AlgClosureReal} [CharP (ResidueField V) 13]
  {r : LocalData V 13 13} {D : (ResidueField V)[X]} {η : V} {T : V[X]}
local notation "π" => residue V

noncomputable def q (r : LocalData V 13 13) (T : V[X]) (i : Row) := project r.B (T^2) i

omit [CharP (ResidueField V) 13] in
lemma normalized_pair (hL : r.L=C η*T) :
    ∃ u v : V, (u=1 ∨ v=1) ∧
      ∀ i : Row, j r i*u^2-2*e r i*u*v+η^2*q r T i*v^2=0 := by
  obtain ⟨u,v,h,hp⟩ := r.prog.primitive
  refine ⟨u,v,h,fun i => ?_⟩
  have hh := eval_rows hp i
  rw [LastGate.rows,Quad.atPair] at hh
  change j r i*u^2-2*e r i*u*v+project r.B (r.L^2) i*v^2=0 at hh
  rwa [hL,mul_pow,← map_pow,project_scale] at hh

omit [CharP (ResidueField V) 13] in
lemma small_pair (hm : IsUnit (minor r)) (hL : r.L=C η*T) (hs : π η=0) :
    ∃ u : V, π u=0 ∧ ∀ i : Row, j r i*u^2-2*e r i*u+η^2*q r T i=0 := by
  obtain ⟨u,v,hp,h⟩ := normalized_pair hL
  have he : minor r*u^2=η^2*(e r .skew*q r T .sixth-e r .sixth*q r T .skew)*v^2 := by
    unfold minor
    linear_combination e r .sixth*h .skew-e r .skew*h .sixth
  have hh := congrArg π he
  rw [map_mul,map_pow,map_mul,map_mul,map_pow,hs,zero_pow (by decide),zero_mul,zero_mul] at hh
  have hu := eq_zero_of_pow_eq_zero
    ((mul_eq_zero.mp hh).resolve_left ((residue_ne_zero_iff_isUnit _).mpr hm))
  have hv := hp.resolve_left (fun he => zero_ne_one (hu.symm.trans (he ▸ map_one π)))
  refine ⟨u,hu,fun i => ?_⟩
  simpa only [hv,one_pow,mul_one] using h i

lemma second_order (hm : IsUnit (minor r)) (hL : r.L=C η*T) (hs : π η=0) :
    ∃ t : V, ∀ i : Row, j r i*(η^2*t)^2-2*e r i*(η^2*t)+η^2*q r T i=0 := by
  obtain ⟨u,-,h⟩ := small_pair hm hL hs
  have he : 2*minor r*u=η^2*(j r .skew*q r T .sixth-j r .sixth*q r T .skew) := by
    unfold minor
    linear_combination j r .sixth*h .skew-j r .skew*h .sixth
  obtain ⟨w,hw⟩ := ((unit_two V (p:=13) (by decide)).mul hm).exists_left_inv
  have hd : η^2∣u :=
    ⟨w*(j r .skew*q r T .sixth-j r .sixth*q r T .skew),by
      rw [mul_left_comm,← he,← mul_assoc,hw,one_mul]⟩
  obtain ⟨t,ht⟩ := hd
  exact ⟨t,fun i => by rw [← ht];exact h i⟩

namespace Chart
variable (h : Chart r D)
include h

theorem lifted_parallel (hi : Independent r D) (hL : r.L=C η*T) (hs : π η=0) (hn : η≠0) :
    ∃ t : V, ∀ i : Row, q r T i=2*t*e r i-η^2*t^2*j r i := by
  obtain ⟨t,ht⟩ := second_order (h.minor_unit hi) hL hs
  refine ⟨t,fun i => mul_left_cancel₀ (pow_ne_zero 2 hn) ?_⟩
  linear_combination ht i

theorem parallel (hi : Independent r D) (hL : r.L=C η*T) (hs : π η=0) (hn : η≠0) :
    ∀ i : Row, project (r.B.map π) ((T.map π)^2) i=
      project (r.B.map π) (D^2) i*project (r.B.map π) ((T.map π)^2) .sixth := by
  obtain ⟨t,ht⟩ := h.lifted_parallel hi hL hs hn
  have h0 : project (r.B.map π) (D^2) .sixth=1 := by
    rw [project,low_rem h.face.degM.le,h.face.topM]
  have ha (i : Row) :
      project (r.B.map π) ((T.map π)^2) i=
        π (2*t)*(π r.z)^26*project (r.B.map π) (D^2) i := by
    have hh := congrArg π (ht i)
    rw [q,e,project_map,Polynomial.map_pow,map_sub,map_mul π (2*t),map_mul π (η^2*t^2),
      map_mul π (η^2),map_pow π η,hs,
      zero_pow (by decide),zero_mul,zero_mul,sub_zero,project_map,h.face.quotient.2,project_scale,
      ← mul_assoc] at hh
    exact hh
  intro i
  rw [ha,ha .sixth,h0]
  ring

end Chart
end MF01.LastGate.CrossLift
