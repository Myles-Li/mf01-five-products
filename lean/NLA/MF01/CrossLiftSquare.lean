import NLA.MF01.CrossLiftThick

open Polynomial IsLocalRing
namespace MF01.LastGate.CrossLift
variable {V : ValuationSubring AlgClosureReal} [CharP (ResidueField V) 13]
  {r : LocalData V 13 13} {D : (ResidueField V)[X]} {H U K R Y : V[X]}
  {γ s t u η a b f : V}
local notation "π" => residue V
local notation "ρ" => Thick.red V

namespace Levels
variable (h : Levels r D H U K R Y γ s t u η a b)
include h

omit [CharP (ResidueField V) 13] in
lemma small_square (hf : IsUnit f) (hp : 13=γ^2*f) :
    ρ γ≠0 ∧ ρ γ^2=0 := square_nil h.param h.small hf hp

lemma at_square (hp : 13=γ^2*f) :
    ∃ T J Z : V[X], r.L=C (γ^2)*T ∧ r.E-C (r.z^26)*r.Q=C (γ^2)*J ∧
      Z=r.B*T+J ∧ Tests r.B Z T J ∧ X^13∣Z-(Y^2-C f*K) := by
  obtain ⟨-,ha,-,hg,-⟩ := h.locked
  obtain ⟨P,he,-⟩ := h.scaled_gap
  obtain ⟨w,hw⟩ := ((residue_ne_zero_iff_isUnit a).mp ha).exists_right_inv
  have hn := pow_ne_zero 2 h.param
  let Z := C w*P
  have hz : r.S^2-r.P-C (r.z^26)*r.Q=C (γ^2)*Z := by
    rw [he,hg,h.square,show Z=_ from rfl,← mul_assoc,← map_mul,mul_assoc,hw,mul_one]
  obtain ⟨T,J,hl,hj,hz',ht⟩ := scaled_quotient hn hz
  refine ⟨T,J,Z,hl,hj,hz',ht,?_⟩
  rw [X_pow_dvd_iff]
  intro i hi
  have he' := h.bottom i hi
  have hU : U=C γ*Y := hg.symm ▸ h.rescale
  rw [hz,hU,mul_pow,← map_pow,hp,map_mul,mul_assoc,← mul_sub,coeff_C_mul,coeff_C_mul,coeff_C_mul] at he'
  rw [coeff_sub,sub_eq_zero,show Z=_ from rfl,coeff_C_mul]
  exact mul_left_cancel₀ hn he'

lemma parallel_thick (hf : IsUnit f) (hp : 13=γ^2*f)
    {T J : V[X]} (hl : r.L=C (γ^2)*T) (he : r.E-C (r.z^26)*r.Q=C (γ^2)*J) :
    ∀ i : Row, project (r.B.map ρ) ((T.map ρ)^2) i=
      project (r.B.map ρ) (r.Q.map ρ) i*project (r.B.map ρ) ((T.map ρ)^2) .sixth := by
  have h0 : project (r.B.map ρ) (r.Q.map ρ) .sixth=1 := by
    have hd := Balanced.degree_Q r
    have hc := (Balanced.monic_Q r).coeff_natDegree
    rw [hd] at hc
    rw [project,rem8,coeff_map,coeff_eq_zero_of_natDegree_lt (hd.trans_lt (by decide : 6<8)),
      map_zero,map_zero,zero_mul,sub_zero,coeff_map,hc,map_one]
  obtain ⟨w,hw⟩ := h.chart.lifted_parallel (h.chart.independent h.nonzero) hl
    (by rw [map_pow,h.small,zero_pow (by decide)]) (pow_ne_zero _ h.param)
  have hz := (h.small_square hf hp).2
  have hE : r.E.map ρ=C ((ρ r.z)^26)*r.Q.map ρ := by
    rw [sub_eq_iff_eq_add.mp he,Polynomial.map_add,Polynomial.map_mul,map_C,map_pow ρ,
      hz,map_zero,zero_mul,zero_add,Polynomial.map_mul,map_C,map_pow ρ]
  have ha (i : Row) : project (r.B.map ρ) ((T.map ρ)^2) i=
      ρ (2*w)*(ρ r.z)^26*project (r.B.map ρ) (r.Q.map ρ) i := by
    have hh := congrArg ρ (hw i)
    rw [q,e,project_map,Polynomial.map_pow,map_sub,map_mul ρ (2*w),map_mul ρ ((γ^2)^2*w^2),
      map_mul ρ ((γ^2)^2),map_pow ρ (γ^2),map_pow ρ γ,hz,
      zero_pow (by decide),zero_mul,zero_mul,sub_zero,project_map,hE,project_scale,
      ← mul_assoc] at hh
    exact hh
  intro i
  rw [ha,ha .sixth,h0]
  ring

end Levels
end MF01.LastGate.CrossLift
