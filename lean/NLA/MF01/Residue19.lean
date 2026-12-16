import NLA.MF01.Lift19

open Polynomial IsLocalRing

namespace MF01.Hermite19

/-- A characteristic-19 system with only four M coefficients and three
    projective coordinates. It includes the full collision chart. -/
def ResidueSystem (F : Type*) [Field F] : Prop :=
  ∃ (z a b : F) (m s r l e : F[X]), m.Monic ∧ m.natDegree = 4 ∧
    (z = 0 ∨ a = 0) ∧ (z ≠ 0 ∨ a ≠ 0 ∨ b ≠ 0 ∨ m ≠ X^4) ∧
    Six ((X+C z)^9*(X-C z)^19*m +
      (C (b*3985034625)*X^19 + C (a*82225)*X^27)) s r l e

lemma residue_system (hc : Candidate 9 19) :
    ∃ V : ValuationSubring K, CharP (ResidueField V) 19 ∧ ResidueSystem (ResidueField V) := by
  obtain ⟨M,S,B,L,E,g,t,w,hm,hd,hg,ht,h,hchart⟩ := restricted hc
  obtain ⟨V,hchar,c,hc,y,hy,hi,_,_,_,ha⟩ := hchart
  let z := y none
  let a := y (some (.inr false))
  let b := y (some (.inr true))
  let u : Fin 4 → V := fun i => y (some (.inl i))
  have hz : (z:K) = c⁻¹ := by
    have hh : (z:K) * c^1 = emb 1 := hy none
    rw [pow_one,map_one] at hh
    exact eq_inv_of_mul_eq_one_left hh
  have hu (i : Fin 4) : (u i:K) = emb (M.coeff (3-i.val))*(z:K)^(i.val+1) := by
    rw [hz,inv_pow,← div_eq_mul_inv]
    exact (eq_div_iff (pow_ne_zero _ hc)).mpr (hy (some (.inl i)))
  have hA : (a:K) = 19 * emb g * (z:K)^5 := by
    rw [hz,inv_pow,← div_eq_mul_inv]
    apply (eq_div_iff (pow_ne_zero _ hc)).mpr
    have hh : (a:K) * c^5 = emb (19*g) := hy (some (.inr false))
    rwa [map_mul,map_ofNat] at hh
  have hB : (b:K) = emb g * (z:K)^13 := by
    rw [hz,inv_pow,← div_eq_mul_inv]
    exact (eq_div_iff (pow_ne_zero _ hc)).mpr (hy (some (.inr true)))
  obtain ⟨m,hmap,hmm,hmd,hmu⟩ := lift_M M hm hd z u hu
  obtain ⟨r,hr,hrc⟩ := lift_rest z
  obtain ⟨s,q,l,e,hs⟩ := normal_six hd h (z:K)
  let P0 : V[X] := (X+C z)^9*(X-C z)^19*m +
    (C (b*3985034625)*X^19 + C a*r)
  have he : P0.map V.toSubring.subtype =
      (X+C (z:K))^9*(X-C (z:K))^19*dil (z:K) 4 (M.map emb) +
      (C (emb g*(z:K)^13*3985034625)*X^19 +
        C (19*emb g*(z:K)^5)*dil (z:K) 27 ((ZPoly.poly rest).map emb)) := by
    simp only [P0,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,
      Polynomial.map_X,Polynomial.map_C,Polynomial.map_sub,hmap,hr,
      map_mul V.toSubring.subtype,map_ofNat V.toSubring.subtype]
    rw [← hA,← hB]
    rfl
  obtain ⟨s',q',l',e',hs'⟩ := hs.reduce V hchar (by decide) he
  let π := residue V
  have hm' := hmm.map π
  have hmd' : (m.map π).natDegree = 4 := (hmm.natDegree_map π).trans hmd
  have hn : π z ≠ 0 ∨ π a ≠ 0 ∨ π b ≠ 0 ∨ m.map π ≠ X^4 := by
    obtain ⟨i,hi⟩ := hi
    rcases i with (_|i|(_|_))
    · exact .inl (ne_zero_of_eq_one hi)
    · right; right; right
      intro hx
      have hu' : π (m.coeff (3-i.val)) = 1 := by rw [hmu]; exact hi
      rw [← coeff_map,hx,coeff_X_pow,if_neg (by omega)] at hu'
      exact zero_ne_one hu'
    · exact .inr (.inl (ne_zero_of_eq_one hi))
    · exact .inr (.inr (.inl (ne_zero_of_eq_one hi)))
  refine ⟨V,hchar,π z,π a,π b,m.map π,s',q',l',e',hm',hmd',ha,hn,?_⟩
  have hreduce := reduce_rest z a r hrc ha
  simp only [P0,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,
    Polynomial.map_X,Polynomial.map_C,Polynomial.map_sub,map_mul (residue V),map_ofNat (residue V)] at hs'
  rw [hreduce] at hs'
  exact hs'

end MF01.Hermite19
