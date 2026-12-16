import NLA.MF01.TripleVolume

/-! The three normalized directions have determinant six, using
the doubled skew row and right coordinate Y = X - 1. -/
open Polynomial IsLocalRing
namespace MF01.LastGate.ContactLift.Ends.Triple
variable {F : Type*} [Field F] [CharP F 13] {B Q : F[X]}

omit [CharP F 13] in
lemma patternJ_rows (hb : B=oct F) :
    project B (patternJ F) .sixth=11 ∧ project B (patternJ F) .fifth=2 ∧
      project B (patternJ F) .skew=12 := by
  have hd : (patternJ F).natDegree≤6 := by unfold patternJ;compute_degree
  have he : rem8 B (patternJ F)=patternJ F := by
    rw [rem8,coeff_eq_zero_of_natDegree_lt (hd.trans_lt (by decide : 6<8)),
      map_zero,zero_mul,sub_zero]
  simp only [project,he,(oct_coeff hb).2.1]
  simp only [patternJ,coeff_X_pow_mul _ 3 3,coeff_X_pow_mul _ 3 2,
    coeff_X_pow_mul _ 3 1,coeff_X_pow_mul _ 3 0,coeff_add,coeff_mul_X]
  norm_num [coeff_mul_X_pow,coeff_one]

lemma patternF_rows (hb : B=oct F) :
    project B (patternF F) .sixth=8 ∧ project B (patternF F) .fifth=1 ∧
      project B (patternF F) .skew=5 := by
  have hd : (patternF F).natDegree≤6 := by unfold patternF;compute_degree
  have he : rem8 B (patternF F)=patternF F := by
    rw [rem8,coeff_eq_zero_of_natDegree_lt (hd.trans_lt (by decide : 6<8)),
      map_zero,zero_mul,sub_zero]
  simp only [project,he,(oct_coeff hb).2.1]
  simp only [patternF,coeff_X_pow_mul _ 3 3,coeff_X_pow_mul _ 3 2,
    coeff_X_pow_mul _ 3 1,coeff_X_pow_mul _ 3 0,coeff_add,coeff_mul_X]
  norm_num [coeff_mul_X_pow]
  linear_combination 3*(Outer.thirteen (R:=F))

lemma final_volume (hb : B=oct F) (a b k : F) (h6 : project B Q .sixth=6*k)
    (h5 : project B Q .fifth=10*k) (hs : project B Q .skew=3*k) :
    volume B (C a*patternJ F) (C b*patternF F) Q=6*a*b*k := by
  obtain ⟨hj6,hj5,hjs⟩ := patternJ_rows hb
  obtain ⟨hf6,hf5,hfs⟩ := patternF_rows hb
  simp only [volume,det3,Quarter.project_scale,hj6,hj5,hjs,hf6,hf5,hfs,h6,h5,hs]
  linear_combination 29*a*b*k*(Outer.thirteen (R:=F))

variable {V : ValuationSubring AlgClosureReal} {c : IntegralUnit V 12 14}
variable {f : Frame c} {g : Block f} {r : Roots g} {z : Chart r}
local notation "π" => residue V

variable {n v : V} {K : V[X]} [CharP (ResidueField V) 13]

theorem Record.false (h : Record z n v K) : False := by
  obtain ⟨hu,p,d,Z,hp,hd,hZ,hz⟩ := h.finish
  have hb : c.reduce.B=oct (ResidueField V) := f.octic
  obtain ⟨h6,h5,hs⟩ := read_q hb f.tail f.left f.right
  simp only [hu,mul_zero,sub_zero,add_zero,zero_pow (by decide : (2:ℕ)≠0)] at h6 h5 hs
  have he := f.specialize hp hZ n
  rw [h.column,hz,final_volume (B:=c.B.map π) hb _ _ _ h6 h5 hs] at he
  have hn : (6:ResidueField V)≠0 := by
    exact_mod_cast (show ((6:ℕ):ResidueField V)≠0 from fun h => (by decide : ¬13∣6)
      ((CharP.cast_eq_zero_iff _ 13 6).mp h))
  have hk := (mul_eq_zero.mp he).resolve_left (mul_ne_zero
    (mul_ne_zero hn (pow_ne_zero 2 h.nonzero)) hd)
  apply f.off
  rw [axis,h6,h5,hs,hk];simp

theorem exclude (H : Recorded c) : False := by
  obtain ⟨f,g,r,z,n,v,K,h⟩ := H
  exact h.false

end MF01.LastGate.ContactLift.Ends.Triple
