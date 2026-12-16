import NLA.MF01.CrossLiftTiltShape

open Polynomial IsLocalRing
namespace MF01.LastGate.CrossLift

variable {V : ValuationSubring AlgClosureReal} [CharP (ResidueField V) 13]
  {r : LocalData V 13 13} {D : (ResidueField V)[X]}
  {χ η w : V} {L A : V[X]}
local notation "π" => residue V

namespace Chart
variable (h : Chart r D)
include h

lemma sixth : π (e r .sixth)=(π r.z)^26 := by
  rw [e,project_map,h.face.quotient.2,project_scale,project,low_rem h.face.degM.le,
    h.face.topM,mul_one]

lemma fifth (ha : D.coeff 2≠0) : π (e r .fifth)≠0 := by
  rw [e,project_map,h.face.quotient.2,project_scale,project,low_rem h.face.degM.le]
  apply mul_ne_zero (pow_ne_zero _ h.unit)
  have hc := h.monic.coeff_natDegree
  rw [h.degree] at hc
  have h4 := coeff_eq_zero_of_natDegree_lt (h.degree.trans_lt (by decide : 3<4))
  have h5 := coeff_eq_zero_of_natDegree_lt (h.degree.trans_lt (by decide : 3<5))
  rw [sq,Band.conv]
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,Nat.reduceSub,h4,h5,hc,
    zero_mul,mul_zero,zero_add,add_zero,mul_one,one_mul,← two_mul]
  exact mul_ne_zero two_unit13 ha

lemma small_axis (ha : D.coeff 2≠0) (hL : r.L=C η*A)
    (hc : χ≠0) (he : η=χ*w) (hw : π w=0) (hj : r.B^2-r.S=C χ*L)
    (h5 : project (r.B.map π) (L.map π) .fifth=0) {i : Row}
    (hi : project (r.B.map π) (L.map π) i≠0) :
    ∃ u : V, π u=0 ∧ ∀ k : Row, j r k*u^2-2*e r k*u+η^2*q r A k=0 := by
  obtain ⟨u,v,hp,hh⟩ := normalized_pair hL
  have hs (k : Row) : j r k=χ*project r.B L k := by rw [j,hj,project_scale]
  have hm : (e r .fifth*project r.B L i-e r i*project r.B L .fifth)*u^2=
      (η*w)*(e r i*q r A .fifth-e r .fifth*q r A i)*v^2 := by
    apply mul_left_cancel₀ hc
    have hk := hh i
    have hq := hh .fifth
    rw [hs] at hk hq
    rw [he] at hk hq ⊢
    linear_combination e r .fifth*hk-e r i*hq
  have hm' := congrArg π hm
  simp only [map_mul π,map_sub π,map_pow π,project_map,h5,hw,mul_zero,zero_mul,sub_zero] at hm'
  have hu := eq_zero_of_pow_eq_zero
    ((mul_eq_zero.mp hm').resolve_left (mul_ne_zero (h.fifth ha) hi))
  have hv := hp.resolve_left (fun he => zero_ne_one (hu.symm.trans (he ▸ map_one π)))
  exact ⟨u,hu,fun k => by simpa only [hv,one_pow,mul_one] using hh k⟩

lemma along_small (hn : η≠0) {u : V} (hu : π u=0)
    (hh : ∀ i : Row, j r i*u^2-2*e r i*u+η^2*q r A i=0) :
    Along D (r.B.map π) (A.map π) := by
  have hw : IsUnit (2*e r .sixth-j r .sixth*u) := by
    rw [← residue_ne_zero_iff_isUnit,map_sub,map_mul,map_mul,map_ofNat,h.sixth,hu,mul_zero,sub_zero]
    exact mul_ne_zero two_unit13 (pow_ne_zero _ h.unit)
  obtain ⟨v,hv⟩ := hw.exists_right_inv
  let t := v*q r A .sixth
  have ht : u=η^2*t := by
    unfold t
    linear_combination -v*hh .sixth-u*hv
  have he (i : Row) : q r A i=(2*e r i-j r i*u)*t := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hn)
    linear_combination hh i+(2*e r i-j r i*u)*ht
  have hr (i : Row) :
      project (r.B.map π) ((A.map π)^2) i=2*((π r.z)^26*project (r.B.map π) (D^2) i)*π t := by
    have he' := congrArg π (he i)
    rw [q,e,project_map,Polynomial.map_pow,map_mul,map_sub,map_mul,map_mul,hu,mul_zero,sub_zero,
      map_ofNat,project_map,h.face.quotient.2,project_scale] at he'
    exact he'
  have h0 : project (r.B.map π) (D^2) .sixth=1 := by
    rw [project,low_rem h.face.degM.le,h.face.topM]
  intro i
  rw [hr,hr,h0]
  ring

end Chart
end MF01.LastGate.CrossLift
