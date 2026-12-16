import NLA.MF01.LastRem13

/-! Common characteristic-13 chart for contact sum 27. Neither
separation nor distinct reduced endpoint values are imposed. -/
open Polynomial IsLocalRing
namespace MF01.LastGate
variable {F : Type*} [Field F]

noncomputable def template (a b : ℕ) (z g : F) (Q : F[X]) :=
  block z a b * Q + C g*(X^26 - C (2*z^13)*X^13)

structure Model27 (F : Type*) [Field F] (a b : ℕ) where
  z : F
  g : F
  Q : F[X]
  S : F[X]
  B : F[X]
  L : F[X]
  E : F[X]
  monic : Q.Monic
  degree : Q.natDegree=5
  nontrivial : z≠0 ∨ g≠0 ∨ Q≠X^5
  rows : FullRows (template a b z g Q) S B L E

namespace LocalData
variable {K : Type*} [Field K] [CharZero K] {V : ValuationSubring K}
    [CharP (ResidueField V) 13] {a b : ℕ} (c : LocalData V a b)
local notation "π" => residue V

lemma reduced_values (ha : 1≤a) (hb : 14≤b) (hs : a+b=27) :
    π c.t= -2*π (c.U.coeff 26)*(π c.z)^26 ∧
    π (c.U.coeff 0)= -(π (c.U.coeff 26))*(π c.z)^26 := by
  obtain ⟨hl,hr⟩ := c.values ha (by omega)
  have hL := congrArg π hl
  have hR := congrArg π hr
  rw [← eval_map_apply,map_neg,map_neg,c.remainder13 ha hb hs] at hL
  rw [← eval_map_apply,c.remainder13 ha hb hs] at hR
  simp only [eval_add,eval_mul,eval_C,eval_pow,eval_X] at hL hR
  have h2 : (2:ResidueField V)≠0 := by
    exact_mod_cast (show ((2:ℕ):ResidueField V)≠0 from fun he =>
      (by decide : ¬13 ∣ 2) ((CharP.cast_eq_zero_iff _ 13 2).mp he))
  constructor
  · apply mul_left_cancel₀ h2
    linear_combination hL-hR
  · apply mul_left_cancel₀ h2
    linear_combination hL+hR

lemma reduced_poly (ha : 1≤a) (hb : 14≤b) (hs : a+b=27) :
    c.P.map π=template a b (π c.z) (π (c.U.coeff 26)) (c.Q.map π)+C (π (c.U.coeff 0)) := by
  rw [c.split_output,Polynomial.map_add,Polynomial.map_mul,block_map,c.remainder13 ha hb hs,
    template]
  simp only [map_mul,map_neg,map_ofNat,map_pow]
  ring

lemma marked (ha : 1≤a) (hb : 14≤b) (hs : a+b=27) :
    π c.z≠0 ∨ π (c.U.coeff 26)≠0 ∨ c.Q.map π≠X^5 := by
  by_contra! h
  obtain ⟨hz,hg,hq⟩ := h
  obtain ⟨ht,hu⟩ := c.reduced_values ha hb hs
  rw [hg,mul_zero,zero_mul] at ht
  rw [hg,neg_zero,zero_mul] at hu
  have he : c.P.map π=X^32 := by
    rw [c.reduced_poly ha hb hs,hz,hg,hq,hu,template,block,map_zero,add_zero,sub_zero,
      zero_mul,add_zero,add_zero,← pow_add,hs,← pow_add]
  rcases c.norm with h|h|⟨i,hi,h⟩
  · exact zero_ne_one (hz.symm.trans h)
  · exact zero_ne_one (ht.symm.trans h)
  · rw [← coeff_map,he,coeff_X_pow,if_neg hi.ne] at h
    exact zero_ne_one h

noncomputable def model27 (ha : 1≤a) (hb : 14≤b) (hs : a+b=27) :
    Model27 (ResidueField V) a b := by
  have hm := c.monicQ (by omega) (by omega)
  have h := (c.prog.map π).full.shift (-(π (c.U.coeff 0)))
  rw [c.reduced_poly ha hb hs,map_neg,← sub_eq_add_neg,add_sub_cancel_right] at h
  exact ⟨_,_,_,_,_,_,_,hm.map π,by rw [hm.natDegree_map,c.degQ,hs],
    c.marked ha hb hs,h⟩

end LocalData

theorem model27_of_candidate {a b : ℕ} (hc : Candidate a b) (ha : 1≤a) (hb : 14≤b)
    (hs : a+b=27) :
    ∃ V : ValuationSubring AlgClosureReal, CharP (ResidueField V) 13 ∧
      Nonempty (LocalData V a b) ∧ Nonempty (Model27 (ResidueField V) a b) := by
  obtain ⟨V,hV,⟨c⟩⟩ := local_data hc (by omega) (by omega)
    (by decide : Nat.Prime 13) (by decide)
  exact ⟨V,hV,⟨c⟩,⟨c.model27 ha hb hs⟩⟩

end MF01.LastGate
