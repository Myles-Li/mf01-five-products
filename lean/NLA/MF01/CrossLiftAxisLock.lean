import NLA.MF01.CrossLiftLines

open Polynomial IsLocalRing
namespace MF01.LastGate.CrossLift

lemma no_along {F : Type*} [Field F] [CharP F 13]
    {z x y : F} {D S B L E A T : F[X]} (h : Face z D S B L E)
    (ha : D.coeff 2≠0) (hb : D.coeff 1≠0) (hc : D.coeff 0=0)
    (ht : Tests B (axisPair z D x y) A T) (hn : x≠0 ∨ y≠0) :
    x≠0 ∧ ¬Along D B A := by
  let w := (D.coeff 2)⁻¹
  have hw : w≠0 := inv_ne_zero ha
  have hg := h.dil hw
  have hh := checks hg (ht.axis_dil w h.degree.le h.rows.degB)
    (hn.imp (fun hh => mul_ne_zero hh (pow_ne_zero 20 hw)) (fun hh => mul_ne_zero hh hw))
  have h1 : (dil w 3 D).coeff 2=1 := by
    rw [dil_coeff w h.degree.le]
    norm_num [w,ha]
  have h0 : (dil w 3 D).coeff 0=0 := by rw [dil_coeff w h.degree.le,hc,zero_mul]
  have he : x*w^20≠0 ∧ ¬Along (dil w 3 D) (dil w 8 B) (dil w 25 A) := by
    have hp := h.factors
    rw [hc] at hp
    rcases two_axes ha hb hp with hs|hs
    · apply Lines.six.close hg hh h1 _ h0
      rw [dil_coeff w h.degree.le,hs]
      norm_num [w]
      field_simp
    apply Lines.ten.close hg hh h1 _ h0
    rw [dil_coeff w h.degree.le,hs]
    norm_num [w]
    field_simp
    linear_combination -(zero13 (F:=F))
  exact ⟨left_ne_zero_of_mul he.1,fun hh => he.2 (hh.dilate w h.degree.le h.rows.degB ht.degT)⟩

variable {V : ValuationSubring AlgClosureReal} [CharP (ResidueField V) 13]
  {r : LocalData V 13 13} {D : (ResidueField V)[X]} {H U K R F I T J : V[X]}
  {γ η e lam : V}
local notation "π" => residue V

namespace Axis
variable (h : Axis r D H U K R F I T J γ η e lam)
include h

lemma relative_small (hj : J.map π≠0) : ∃ s : V, η=γ*s ∧ π s=0 := by
  have hz : π (J.coeff 12)≠0 := by
    intro he
    exact hj (by rw [h.J_eq,coeff_map,he,map_zero,zero_mul])
  obtain ⟨v,hv⟩ := ((residue_ne_zero_iff_isUnit _).mp hz).exists_right_inv
  have he := congrArg (fun P : V[X] => P.coeff 12) h.scaled
  rw [coeff_C_mul,coeff_C_mul] at he
  refine ⟨U.coeff 12*v,?_,?_⟩
  · rw [← mul_assoc,he,mul_assoc,hv,mul_one]
  rw [map_mul,← coeff_map,h.low,coeff_zero,zero_mul]

lemma lock :
    ∃ (A : V[X]) (s : V), r.L=C η*A ∧ η=γ*s ∧ π s=0 ∧ ¬Along D (r.B.map π) (A.map π) := by
  obtain ⟨x,A,B,hn,hx,hl,ht⟩ := h.axis_tests
  obtain ⟨he,hp⟩ := no_along h.chart.face h.an h.bn h.c0 ht hn
  obtain ⟨s,hs,hw⟩ := h.relative_small (hx he)
  exact ⟨A,s,hl,hs,hw,hp⟩

end Axis
end MF01.LastGate.CrossLift
