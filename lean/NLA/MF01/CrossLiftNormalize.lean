import NLA.MF01.CrossLiftPoint

open Polynomial IsLocalRing
namespace MF01.LastGate.CrossLift
open Digits13.Form
variable {V : ValuationSubring AlgClosureReal} [CharP (ResidueField V) 13]
  {r : LocalData V 13 13} {D : (ResidueField V)[X]}
local notation "ρ" => Thick.red V
local notation "π" => residue V
local notation "ψ" => Thick.bar V

theorem Chart.point (h : Chart r D) (hc : D.coeff 0≠0) :
    ∃ z g f H A M B, Point ψ z g f H A M B := by
  obtain ⟨H,U,K,R,γ,hh,hk⟩ := h.exact_split
  obtain ⟨Y,s,t,u,η,a,b,hs⟩ := hh.levels hc
  obtain ⟨f,hf,hp,hb⟩ := hs.ratio
  obtain ⟨he,-⟩ := hs.locked
  obtain ⟨hl,-,ha⟩ := h.line_only hc
  have hd (i : ℕ) : ψ ((H.map ρ).coeff i)=D.coeff i := by
    rw [coeff_map,Thick.bar_red,← coeff_map,hs.high]
  have hu : IsUnit ((H.map ρ).coeff 2) := (Thick.unit _ _).mpr (by rw [hd];exact ha)
  let v := hu.unit⁻¹
  have hv : ψ v=(D.coeff 2)⁻¹ := by
    have he : (v:Thick V)*(H.map ρ).coeff 2=1 := hu.unit.inv_val
    apply eq_inv_of_mul_eq_one_left
    rw [← hd,← map_mul,he,map_one]
  have h2 : (twist v 3 (H.map ρ)).coeff 2=1 := by
    rw [Weight.coeff,show (3-(↑(2:ℕ)):ℤ)=1 by decide,wtU,zpow_one]
    exact hu.unit.inv_val
  have h0 : ψ ((twist v 3 (H.map ρ)).coeff 0)=(D.coeff 2)⁻¹^3*D.coeff 0 := by
    rw [Weight.coeff,wt_map,hv,hd]
    norm_num
  have h1 : ψ ((twist v 3 (H.map ρ)).coeff 1)=D.coeff 1*(D.coeff 2)⁻¹^2 := by
    rw [Weight.coeff,wt_map,hv,hd]
    norm_num
    ring
  have hz : ψ (wtU v 1 (ρ r.z))=π r.z*(D.coeff 2)⁻¹ := by
    rw [wt_map,hv,Thick.bar_red,zpow_one,mul_comm]
  refine ⟨_,_,_,_,_,_,_,(hs.thick_rows hk hf hp).dilate v,
    wt_ne _ _ (hs.small_square hf hp).1,?_,h2,?_,?_,?_,?_⟩
  · rw [wt_map,Thick.bar_red,hs.small,mul_zero]
  · rw [Thick.unit,h0]
    exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero ha)) hc
  · rw [h0,h1,mul_comm (D.coeff 1)]
    exact move_line ha hl
  · rw [h1,hz]
    exact he.points
  rw [h0,h1,hz,wt_map,hv,Thick.bar_red]
  exact move_ratio (inv_ne_zero ha) he (by rw [← hb,map_mul])

end MF01.LastGate.CrossLift
