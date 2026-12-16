import NLA.MF01.CrossLiftMiddle

/-! An integral implicit argument by divisibility. A smallest offending
    coefficient would give a nonzero polynomial killed by the unit
    constant term of D in the truncated residue ring. -/
open Polynomial IsLocalRing
namespace MF01.LastGate.CrossLift
variable {V : ValuationSubring AlgClosureReal}
local notation "π" => residue V

lemma offending {a : V} {U : V[X]} (ha : a≠0) (hu : U.natDegree≤12)
    (hn : ¬C a∣U) :
    ∃ (s t : V) (J : V[X]), s≠0 ∧ a=s*t ∧ π t=0 ∧ U=C s*J ∧ J.map π≠0 := by
  let xs := (List.range 13).map U.coeff
  obtain ⟨s,hs,h⟩ := Truncated19.choose_common (a::xs) (by simp)
  obtain ⟨t,ht⟩ := h a (by simp)
  have hs0 : s≠0 := fun he => ha (by rw [ht,he,zero_mul])
  have hd : C s∣U := by
    rw [C_dvd_iff_dvd_coeff]
    intro i
    by_cases hi : i<13
    · exact h _ (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨i,List.mem_range.mpr hi,rfl⟩))
    rw [coeff_eq_zero_of_natDegree_lt (hu.trans_lt (by omega : 12 < i))]
    exact dvd_zero _
  have hz : π t=0 := by
    by_contra hc
    obtain ⟨u,hu'⟩ := ((residue_ne_zero_iff_isUnit _).mp hc).exists_right_inv
    apply hn
    exact (show C a∣C s from ⟨C u,by rw [← map_mul,ht,mul_assoc,hu',mul_one]⟩).trans hd
  obtain ⟨J,hJ⟩ := hd
  refine ⟨s,t,J,hs0,ht,hz,hJ,?_⟩
  rcases List.mem_cons.mp hs with he|he
  · exact (hn (he ▸ (show C s∣U from ⟨J,hJ⟩))).elim
  obtain ⟨i,-,hi⟩ := List.mem_map.mp he
  rw [hJ,coeff_C_mul] at hi
  have hx := mul_left_cancel₀ hs0 (hi.trans (mul_one _).symm)
  intro hf
  have hh := congrArg (fun P : (ResidueField V)[X] => P.coeff i) hf
  rw [coeff_map,hx,map_one,coeff_zero] at hh
  exact one_ne_zero hh

variable {r : LocalData V 13 13} {D : (ResidueField V)[X]}
    {H U K R : V[X]} {γ : V}

namespace Split
variable (h : Split r D H U K R γ)
include h

lemma divide {s t u : V} {J : V[X]} (hs : s≠0)
    (hg : γ=s*t) (hp : (13:V)=s*u) (hJ : U=C s*J) (i : ℕ) (hi : i<13) :
    2*(H*J).coeff i+s*(J^2).coeff (i+13)=(C t).coeff i+u*K.coeff (i+13) := by
  have he := h.middle i hi
  rw [hJ,← mul_assoc,mul_comm H (C s),mul_assoc,coeff_C_mul,mul_pow,← map_pow,
    coeff_C_mul,hg,map_mul,coeff_C_mul,hp] at he
  apply mul_left_cancel₀ hs
  linear_combination he

variable [CharP (ResidueField V) 13]

lemma implicit_dvd (hc : D.coeff 0≠0) {a : V} (ha : a≠0) (hg : a∣γ)
    (hp : a∣(13:V)) : C a∣U := by
  by_contra hn
  obtain ⟨s,t,J,hs,ht,hz,hJ,hne⟩ := offending ha h.degree hn
  obtain ⟨u,hu⟩ := hg
  obtain ⟨v,hv⟩ := hp
  rw [ht,mul_assoc] at hu hv
  have hπ : π s=0 := by
    have he := h.low
    rw [hJ,Polynomial.map_mul,map_C,mul_eq_zero] at he
    exact C_eq_zero.mp (he.resolve_right hne)
  have hd : X^13∣D*J.map π := by
    rw [X_pow_dvd_iff]
    intro i hi
    have he := congrArg π (h.divide hs hu hv hJ i hi)
    rw [map_add,map_add,map_mul π,map_mul π,map_mul π,map_ofNat,hπ,zero_mul,add_zero,
      ← coeff_map,Polynomial.map_mul,h.high,← coeff_map,map_C,map_mul,hz,zero_mul,
      map_zero,coeff_zero,map_mul,hz,zero_mul,zero_mul,zero_add] at he
    exact (mul_eq_zero.mp he).resolve_left two_unit13
  have hx : IsCoprime X D := by
    apply irreducible_X.coprime_iff_not_dvd.mpr
    rwa [X_dvd_iff]
  have hh : X^13∣J.map π := hx.pow_left.dvd_of_dvd_mul_left hd
  have hj := h.degree
  rw [hJ,natDegree_C_mul hs] at hj
  exact hne (by
    ext i
    rw [coeff_zero]
    by_cases hi : i<13
    · exact X_pow_dvd_iff.mp hh i hi
    exact coeff_eq_zero_of_natDegree_lt (natDegree_map_le.trans_lt (hj.trans_lt (by omega))))

end Split
end MF01.LastGate.CrossLift
