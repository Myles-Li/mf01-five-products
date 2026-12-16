import NLA.MF01.CrossLiftLeading

open Polynomial IsLocalRing
namespace MF01.LastGate.CrossLift
variable {V : ValuationSubring AlgClosureReal} [CharP (ResidueField V) 13]
  {r : LocalData V 13 13} {D : (ResidueField V)[X]} {H U K R F I T J : V[X]}
  {γ η e lam : V}
local notation "π" => residue V

namespace Axis
variable (h : Axis r D H U K R F I T J γ η e lam)
include h

omit [CharP (ResidueField V) 13] in
lemma degN : (F-C lam*r.Q).natDegree≤12 :=
  (natDegree_sub_le _ _).trans (max_le h.fdeg
    ((natDegree_C_mul_le _ _).trans ((Balanced.degree_Q r).le.trans (by decide))))

lemma triangle {ξ t : V} {Y : V[X]} (hn : ξ≠0) (he : η=ξ*t)
    (hy : F-C lam*r.Q=C ξ*Y) :
    Triangle D (Y.map π) (π t*(J.map π).coeff 12) := by
  refine ⟨h.chart.monic,h.chart.degree,h.c0,h.bn,natDegree_map_le.trans ?_,?_,?_⟩
  · have hd := h.degN
    rwa [hy,natDegree_C_mul hn] at hd
  · have hz := h.zero
    rw [hy,coeff_C_mul] at hz
    rw [coeff_map,(mul_eq_zero.mp hz).resolve_left hn,map_zero]
  intro i hi
  obtain ⟨x,hx,hr⟩ := h.primary i hi
  rw [hy,Br.scale,coeff_C_mul,he,mul_assoc] at hx
  have hh := congrArg π (mul_left_cancel₀ hn hx)
  rw [← coeff_map,Br.map,map_ofNat,h.chart.face.sq_root,Br.left_shift,
    coeff_X_pow_mul,map_mul,hr,h.J_eq] at hh
  rw [hh,map_mul C, mul_assoc (C (π t)),derivative_C_mul,derivative_C_mul,derivative_C_mul,coeff_C_mul,coeff_C_mul,coeff_C_mul]
  ring

lemma divide : C η∣F-C lam*r.Q := by
  by_contra hn
  obtain ⟨ξ,t,Y,hξ,he,ht,hy,hY⟩ := offending h.en h.degN hn
  obtain ⟨x,hx,h0⟩ := (h.triangle hξ he hy).column
  rw [ht,zero_mul] at h0
  exact hY (by rw [hx,h0.mpr rfl,map_zero,zero_mul])

lemma column :
    ∃ (Y : V[X]) (x : ResidueField V), F-C lam*r.Q=C η*Y ∧
      Y.map π=C x*direct (D.coeff 2) (D.coeff 1) ∧ (x≠0 ∨ π e≠0) ∧
        (x≠0 → J.map π≠0) := by
  obtain ⟨Y,hy⟩ := h.divide
  obtain ⟨x,hx,h0⟩ := (h.triangle h.en (mul_one η).symm hy).column
  rw [map_one,one_mul] at h0
  refine ⟨_,_,hy,hx,h.visible.symm.imp_left (fun hn hz => hn (h0.mp hz)),?_⟩
  intro hn he
  exact hn (h0.mpr (by rw [he,coeff_zero]))

end Axis
end MF01.LastGate.CrossLift
