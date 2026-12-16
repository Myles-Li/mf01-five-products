import NLA.MF01.CrossLiftThickRows

open Polynomial IsLocalRing
namespace MF01.LastGate.CrossLift
variable {V : ValuationSubring AlgClosureReal} [CharP (ResidueField V) 13]
  {r : LocalData V 13 13} {D : (ResidueField V)[X]} {H U K R Y : V[X]}
  {γ s t u η a b f : V}
local notation "ρ" => Thick.red V
local notation "π" => residue V

theorem Levels.thick_rows (h : Levels r D H U K R Y γ s t u η a b)
    (hk : Correction r K R γ) (hf : IsUnit f) (hp : 13=γ^2*f) :
    ThickRows (ρ r.z) (ρ γ) (ρ f) (H.map ρ) (Y.map ρ) (r.Q.map ρ) (r.B.map ρ) := by
  obtain ⟨T,ht,hq⟩ := h.thick_packet hk hf hp
  have hz : IsUnit (ρ r.z) := (Thick.unit _ _).mpr h.chart.unit
  have hg := (h.small_square hf hp).2
  have hs := h.locked.2.2.2.1
  have hu : U=C γ*Y := hs.symm ▸ h.rescale
  have hd := h.degree
  rw [hu,natDegree_C_mul h.param] at hd
  refine ⟨hz,hf.map ρ,hg,natDegree_map_le.trans h.top_cubic.1,
    by rw [coeff_map,h.top_cubic.2.1,map_one],natDegree_map_le.trans hd,
    natDegree_map_le.trans (Balanced.degree_Q r).le,natDegree_map_le.trans r.prog.degB,
    by rw [coeff_map,r.prog.topB,map_one],?_,?_,?_,by rw [ht];rfl,by rw [ht];rfl,
    by rw [ht];exact hq⟩
  · intro i
    have he := h.high_band i
    rw [hu,mul_left_comm H,coeff_C_mul] at he
    have hh := congrArg ρ he
    rw [map_sub,map_mul ρ 13,map_ofNat ρ 13,Thick.prime,zero_mul,sub_zero,map_add,
      map_mul ρ 2,map_mul ρ γ,map_ofNat,← coeff_map,← coeff_map,← coeff_map,
      Polynomial.map_pow,Polynomial.map_mul,← mul_assoc] at hh
    exact hh
  · intro i hi
    have he := congrArg ρ (h.middle_band hs hp i hi)
    rw [map_mul ρ 2,map_ofNat,map_add,map_mul ρ γ,map_sub,map_mul ρ f,← coeff_map,
      ← coeff_map,← coeff_map,← coeff_map,Polynomial.map_mul,map_C,map_one,
      Polynomial.map_pow] at he
    have hc := congrArg (fun P : (Thick V)[X] => P.coeff (i+13))
      (hk.times_gamma h.pascal hz hg)
    rw [coeff_C_mul,coeff_C_mul] at hc
    linear_combination he+ρ f*hc
  intro i hi
  have he := coeff_eq_zero_of_natDegree_lt (r.prog.degJ.trans_lt hi)
  rw [coeff_sub,sub_eq_zero,h.root,hu] at he
  rw [← Polynomial.map_pow,coeff_map,he,← coeff_map,Polynomial.map_add,
    Polynomial.map_mul,Polynomial.map_pow,map_X,Polynomial.map_mul,map_C]

theorem Chart.thick (h : Chart r D) (hc : D.coeff 0≠0) :
    ∃ (g f : Thick V) (H A : (Thick V)[X]),
      g≠0 ∧ Thick.bar V g=0 ∧ H.map (Thick.bar V)=D ∧
      ThickRows (ρ r.z) g f H A (r.Q.map ρ) (r.B.map ρ) := by
  obtain ⟨H,U,K,R,γ,hh,hk⟩ := h.exact_split
  obtain ⟨Y,s,t,u,η,a,b,hs⟩ := hh.levels hc
  obtain ⟨f,hf,hp,-⟩ := hs.ratio
  refine ⟨ρ γ,ρ f,H.map ρ,Y.map ρ,(hs.small_square hf hp).1,hs.small,?_,
    hs.thick_rows hk hf hp⟩
  rw [map_map]
  exact hs.high

end MF01.LastGate.CrossLift
