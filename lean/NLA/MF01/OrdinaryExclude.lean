import NLA.MF01.IntegralRoots
import NLA.MF01.SepChart

/-! The ordinary directions are excluded over the valuation ring. -/

open Polynomial IsLocalRing
namespace MF01.Hermite19

variable {V : ValuationSubring K} {F : Type*} [Field F] [CharP F 19]

theorem only_special (π : V →+* F) {M A S B L E : V[X]} {g : V}
    (hu : IsUnit (2:V)) (hm : M.Monic) (hd : M.natDegree = 4)
    (hg : g ≠ 0) (ha : A.map π = X^19)
    (h : Six (X^9*(X-1)^19*M+C g*A) S B L E) :
    π g = 0 ∧ M.map π = X^3*(X-1) := by
  have hh := h.map π
  have : Fact (Nat.Prime 19) := ⟨by decide⟩
  rw [Polynomial.map_add,Polynomial.map_mul,Polynomial.map_mul,Polynomial.map_pow,
    Polynomial.map_pow,Polynomial.map_sub,Polynomial.map_X,Polynomial.map_one,
    Polynomial.map_mul,Polynomial.map_C,ha,sub_pow_char (p:=19),one_pow] at hh
  have h' : Six (X^9*(X^19-C ((1:F)^19))*M.map π+C (π g)*X^19)
      (S.map π) (B.map π) (L.map π) (E.map π) := by rw [one_pow,map_one];exact hh
  obtain ⟨hg',c,hc,hq⟩ := separate_quartic (one_ne_zero (α:=F)) (hm.map π)
    ((hm.natDegree_map π).trans hd) h'
  rw [map_one] at hc
  refine ⟨hg',?_⟩
  rcases hq with he|he
  · rw [hc,he,map_zero,sub_zero]
    ring
  obtain ⟨r,s,t,δ,hr,hs,ht,hδ,hM⟩ := lift_ordinary_quartic π hm hc hu
  have hsix : Six (Truncated19.ordinaryP A r s t δ g) S B L E := by
    rw [hM] at h
    unfold Truncated19.ordinaryP
    convert h using 1
    ring
  rw [← ht] at he
  exact (Truncated19.no_ordinary π hu hr hs hδ hg' hg he ha hsix).elim

lemma two_unit (V : ValuationSubring K) [CharP (ResidueField V) 19] :
    IsUnit (2:V) := by
  by_contra h
  have he := (residue_eq_zero_iff (R:=V) (2:V)).mpr ((mem_maximalIdeal _).mpr h)
  rw [map_ofNat] at he
  have hn : (2:ResidueField V) ≠ 0 := by
    exact_mod_cast (cast19_ne (F:=ResidueField V) 2 (by decide))
  exact hn he

noncomputable def endpoint (q : V) (r : V[X]) : V[X] :=
  C (q^8*3985034625)*((X-C q)^19+C (q^19)) + C 19*taylor (-q) r

lemma endpoint_residue (π : V →+* F) {q : V} (hq : 2*q=1) (r : V[X]) :
    (endpoint q r).map π = X^19 := by
  have : Fact (Nat.Prime 19) := ⟨by decide⟩
  have hn : (3985034625:F) = 2^8 := by
    rw [show (2:F)^8 = 256 by norm_num]
    exact_mod_cast CharP.natCast_eq_natCast' F 19 (a:=3985034625) (b:=256) (by decide)
  have hz : (19:F) = 0 := by exact_mod_cast CharP.cast_eq_zero F 19
  have hq' := congrArg π hq
  rw [map_mul,map_ofNat,map_one] at hq'
  simp only [endpoint,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_C,
    Polynomial.map_pow,Polynomial.map_sub,Polynomial.map_X,map_mul π,map_pow π,map_ofNat π,
    sub_pow_char (p:=19),← map_pow C,sub_add_cancel,hn,hz,map_zero,zero_mul,add_zero]
  rw [mul_comm _ ((2:F)^8),← mul_pow,hq',one_pow,map_one,one_mul]

end MF01.Hermite19
