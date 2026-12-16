import NLA.MF01.CrossLiftDirection

/-! Both columns survive. In particular (13)=(γ²) in the original
    valuation ring, not merely after a discrete change of valuation. -/
open Polynomial IsLocalRing
namespace MF01.LastGate.CrossLift
variable {V : ValuationSubring AlgClosureReal} [CharP (ResidueField V) 13]
  {r : LocalData V 13 13} {D : (ResidueField V)[X]} {H U K R Y : V[X]}
  {γ s t u η a b : V}
local notation "π" => residue V

theorem Chart.finite {α β : ResidueField V} {T J : (ResidueField V)[X]}
    (h : Chart r D) (hc : D.coeff 0≠0)
    (hg : Necessary (π r.z) D (r.B.map π) α β T J) :
    Simple.Active (D.coeff 1*(D.coeff 2)⁻¹^2) (π r.z*(D.coeff 2)⁻¹) α (β*(D.coeff 2)⁻¹) := by
  obtain ⟨hl,-,ha⟩ := h.line_only hc
  have hw := inv_ne_zero ha
  have hb := h.face.rows.degB
  have h1 := h.degree.le
  apply Simple.normalized (h.face.dil hw) (hg.dilate hw h1 hb)
  · rw [dil_coeff _ h1]
    norm_num [ha]
  · rw [dil_coeff _ h1]
  · rw [dil_coeff _ h1]
    have he : D.coeff 0= -2*D.coeff 2^3-4*D.coeff 2*D.coeff 1 := by
      unfold line at hl
      linear_combination 2*hl-D.coeff 0*(zero13 (F:=ResidueField V))
    rw [he]
    norm_num
    field_simp
  rw [dil_coeff _ h1]
  exact mul_ne_zero hc (pow_ne_zero _ hw)

namespace Levels
variable (h : Levels r D H U K R Y γ s t u η a b)
include h

theorem locked :
    Simple.Active (D.coeff 1*(D.coeff 2)⁻¹^2) (π r.z*(D.coeff 2)⁻¹)
      (π a/(4*(D.coeff 0)^13)) (π b*(D.coeff 2)⁻¹) ∧
      π a≠0 ∧ π b≠0 ∧ γ=s ∧ X^13∣C 2*(D*Y.map π)-1 := by
  obtain ⟨T,J,-,-,hg,-⟩ := h.system
  have he := h.chart.finite h.nonzero hg
  have ha : π a≠0 := fun hz => he.left (by rw [hz,zero_div])
  exact ⟨he,ha,left_ne_zero_of_mul he.right,
    h.first.trans (by rw [(h.active ha).2,mul_one]),h.inverse ha⟩

theorem ratio : ∃ f : V, IsUnit f ∧ 13=γ^2*f ∧ a*f=b := by
  obtain ⟨-,ha,hb,he,-⟩ := h.locked
  have hua := (IsLocalRing.residue_ne_zero_iff_isUnit a).mp ha
  have hub := (IsLocalRing.residue_ne_zero_iff_isUnit b).mp hb
  obtain ⟨f,hf⟩ := (hua.dvd : a∣b)
  refine ⟨f,?_,?_,hf.symm⟩
  · rw [hf] at hub
    exact isUnit_of_mul_isUnit_right hub
  rw [he,h.square,mul_assoc,← hf,h.second]

end Levels

theorem Chart.locked (h : Chart r D) (hc : D.coeff 0≠0) :
    ∃ H U K R Y γ s t u η a b f, Levels r D H U K R Y γ s t u η a b ∧
      γ=s ∧ IsUnit f ∧ 13=γ^2*f ∧ a*f=b ∧
      Simple.Active (D.coeff 1*(D.coeff 2)⁻¹^2) (π r.z*(D.coeff 2)⁻¹)
        (π a/(4*(D.coeff 0)^13)) (π b*(D.coeff 2)⁻¹) := by
  obtain ⟨H,U,K,R,γ,hh⟩ := h.split
  obtain ⟨Y,s,t,u,η,a,b,hs⟩ := hh.levels hc
  obtain ⟨he,-,-,hg,-⟩ := hs.locked
  obtain ⟨f,hf,hp,hb⟩ := hs.ratio
  exact ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,hs,hg,hf,hp,hb,he⟩

end MF01.LastGate.CrossLift
