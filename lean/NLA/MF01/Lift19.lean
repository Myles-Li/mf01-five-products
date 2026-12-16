import NLA.MF01.Normalize19

open Polynomial IsLocalRing

namespace MF01.Hermite19

variable {V : ValuationSubring K}

lemma lift_rest (z : V) : ∃ r : V[X],
    r.map V.toSubring.subtype = dil (z:K) 27 ((ZPoly.poly rest).map emb) ∧
    ∀ i, r.coeff i = (rest.getD i 0 : V) * z^(27-i) := by
  have hd : ((ZPoly.poly rest).map emb).natDegree ≤ 27 :=
    natDegree_map_le.trans rest_degree.le
  have he (i : ℕ) :
      (dil (z:K) 27 ((ZPoly.poly rest).map emb)).coeff i =
      V.toSubring.subtype ((rest.getD i 0 : V) * z^(27-i)) := by
    rw [dil_coeff _ hd,coeff_map,ZPoly.poly_coeff,map_mul,map_pow,map_intCast,map_intCast]
    rfl
  have hi : CoeffIn V.toSubring (dil (z:K) 27 ((ZPoly.poly rest).map emb)) := by
    intro i
    rw [he]
    exact ((rest.getD i 0 : V) * z^(27-i)).property
  obtain ⟨r,hr⟩ := hi.lift
  refine ⟨r,hr,fun i => ?_⟩
  apply V.toSubring.subtype_injective
  rw [← coeff_map,hr,he]

lemma reduce_rest (z a : V) (r : V[X])
    (hr : ∀ i, r.coeff i = (rest.getD i 0 : V) * z^(27-i))
    (ha : residue V z = 0 ∨ residue V a = 0) :
    C (residue V a) * r.map (residue V) = C (residue V a * 82225) * X^27 := by
  ext i
  rw [coeff_C_mul,coeff_map,hr,map_mul,map_intCast,map_pow,coeff_C_mul_X_pow]
  by_cases hi : i = 27
  · subst i
    rw [show rest.getD 27 0 = (82225:ℤ) by decide]
    norm_num
  rw [if_neg hi]
  by_cases hh : i < 27
  · rcases ha with hz|hz
    · rw [hz,zero_pow (by omega),mul_zero,mul_zero]
    · rw [hz,zero_mul]
  · rw [List.getD,List.getElem?_eq_none (show rest.length ≤ i by
      rw [show rest.length = 28 by decide]; omega)]
    simp

lemma lift_M (M : ℝ[X]) (hm : M.Monic) (hd : M.natDegree = 4)
    (z : V) (u : Fin 4 → V)
    (hu : ∀ i, (u i:K) = emb (M.coeff (3-i.val)) * (z:K)^(i.val+1)) :
    ∃ m : V[X], m.map V.toSubring.subtype = dil (z:K) 4 (M.map emb) ∧
    m.Monic ∧ m.natDegree = 4 ∧ ∀ i, m.coeff (3-i.val) = u i := by
  let D := dil (z:K) 4 (M.map emb)
  have hd' : (M.map emb).natDegree ≤ 4 := natDegree_map_le.trans hd.le
  have hdd : D.natDegree ≤ 4 := (dil_deg _ _ _).trans hd'
  have hc : D.coeff 4 = 1 := by
    dsimp [D]
    rw [dil_coeff _ hd',coeff_map,monic_coeff_at hm hd,map_one]
    simp
  have he (i : Fin 4) : D.coeff (3-i.val) = (u i:K) := by
    dsimp [D]
    rw [dil_coeff _ hd',coeff_map,hu,show 4-(3-i.val) = i.val+1 by omega]
  have hi : CoeffIn V.toSubring D := by
    intro i
    by_cases ht : 4 < i
    · rw [coeff_eq_zero_of_natDegree_lt (hdd.trans_lt ht)]
      exact V.zero_mem
    by_cases h4 : i = 4
    · rw [h4,hc]
      exact V.one_mem
    let j : Fin 4 := ⟨3-i,by omega⟩
    rw [show i = 3-j.val by dsimp [j];omega,he]
    exact Subtype.property _
  obtain ⟨m,heq⟩ := hi.lift
  have hmd : m.natDegree ≤ 4 := by
    rw [← natDegree_map_eq_of_injective V.toSubring.subtype_injective,heq]
    exact hdd
  have hmc : m.coeff 4 = 1 := by
    apply V.toSubring.subtype_injective
    rw [← coeff_map,heq,hc,map_one]
  refine ⟨m,heq,monic_of_natDegree_le_of_coeff_eq_one _ hmd hmc,
    natDegree_eq_of_le_of_coeff_ne_zero hmd (by rw [hmc]; exact one_ne_zero),?_⟩
  intro i
  apply V.toSubring.subtype_injective
  rw [← coeff_map,heq,he]
  rfl

end MF01.Hermite19
