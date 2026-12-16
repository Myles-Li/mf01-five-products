import NLA.MF01.CrossLiftTiltImage

open Polynomial IsLocalRing
namespace MF01.LastGate.CrossLift

lemma Face.tilt_shape {F : Type*} [Field F] [CharP F 13] {z : F} {D S B L E : F[X]}
    (h : Face z D S B L E) (ha : D.coeff 2≠0) (hb : D.coeff 1= -3*D.coeff 2^2)
    (hc : D.coeff 0=0) :
    ∃ u : F, u≠0 ∧ S=X^14*(X+C u)^2 ∧ B=X^7*(X+C u) := by
  let u := 7*D.coeff 2
  have h1 : 2*u=D.coeff 2 := by
    unfold u
    linear_combination D.coeff 2*(zero13 (F:=F))
  have h2 : u^2=D.coeff 1 := by
    unfold u
    linear_combination 4*D.coeff 2^2*(zero13 (F:=F))-hb
  have hn : u≠0 := fun hz => ha (by rw [← h1,hz,mul_zero])
  have hd : D=X*(X+C u)^2 := by
    conv_lhs => rw [cubic_eq h.monic h.degree,hc,← h1,← h2]
    rw [map_zero,map_pow,map_mul,map_ofNat]
    ring
  have hs : S=X^14*(X+C u)^2 := by rw [h.sq_root,hd];ring
  have hm : (X^7*(X+C u)).Monic := (monic_X.pow 7).mul (monic_X_add_C _)
  have ht : (X^7*(X+C u)).natDegree=8 := by
    rw [(monic_X.pow 7).natDegree_mul (monic_X_add_C _),natDegree_X_pow,natDegree_X_add_C]
  have h8 := hm.coeff_natDegree
  rw [ht] at h8
  refine ⟨u,hn,hs,?_⟩
  apply octic_unique h.rows.degB h.rows.topB ht.le h8 (S:=S)
  · intro i hi
    exact sub_eq_zero.mp ((coeff_sub _ _ _).symm.trans
      (coeff_eq_zero_of_natDegree_lt (h.rows.degJ.trans_lt hi)))
  intro i _
  rw [mul_pow,← pow_mul,hs]

variable {V : ValuationSubring AlgClosureReal} [CharP (ResidueField V) 13]
  {r : LocalData V 13 13} {D : (ResidueField V)[X]} {H U K R F I T J : V[X]}
  {γ η e lam : V}
local notation "π" => residue V

namespace Axis
variable (h : Axis r D H U K R F I T J γ η e lam)
include h

lemma leading_j (hb : D.coeff 1= -3*D.coeff 2^2) {s : V}
    (hs : η=γ*s) (hz : π s=0) :
    ∃ (χ v : V) (L : V[X]), χ≠0 ∧ η=χ*v ∧ π v=0 ∧ r.B^2-r.S=C χ*L ∧
      project (r.B.map π) (L.map π) .fifth=0 ∧
      (project (r.B.map π) (L.map π) .sixth≠0 ∨
        project (r.B.map π) (L.map π) .skew≠0) := by
  obtain ⟨χ,w,L,hn,hg,hj,ha⟩ := choose_level h.param
    (r.prog.degJ.trans (by decide : 6≤12))
  obtain ⟨u,hu,hS,hB⟩ := h.chart.face.tilt_shape h.an hb h.c0
  have hd := r.prog.degJ
  rw [hj,natDegree_C_mul hn] at hd
  have he := h.tilted hn hg hj hs hz
  rw [hS,hB] at he
  obtain ⟨hw,hv⟩ := tilt_low hu he
  exact ⟨χ,w*s,L,hn,by rw [hs,hg,mul_assoc],by rw [map_mul,hz,mul_zero],hj,
    tilt_image _ hu (natDegree_map_le.trans hd) (ha.resolve_left (not_not.mpr hw)) hv⟩

end Axis
end MF01.LastGate.CrossLift
