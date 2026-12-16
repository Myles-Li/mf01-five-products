import NLA.MF01.UnitProgram

/-! The original real problem leaves two families of integral lifts.
In particular, the five ordinary separated directions no longer occur. -/

open Polynomial IsLocalRing
namespace MF01.Hermite19

def CollisionProgram (V : ValuationSubring K) : Prop :=
  ∃ (z a b : V) (r m S B L E : V[X]), z ≠ 0 ∧ residue V z = 0 ∧ b ≠ 0 ∧
    a*z^8 = 19*b ∧ (∀ i, r.coeff i = (rest.getD i 0 : V)*z^(27-i)) ∧
    m.Monic ∧ m.natDegree = 4 ∧
    (residue V a ≠ 0 ∨ residue V b ≠ 0 ∨ m.map (residue V) ≠ X^4) ∧
    Six ((X+C z)^9*(X-C z)^19*m + (C (b*3985034625)*X^19+C a*r)) S B L E

theorem surviving_programs (hc : Candidate 9 19) :
    ∃ V : ValuationSubring K, CharP (ResidueField V) 19 ∧
      (CollisionProgram V ∨ SpecialProgram V) := by
  obtain ⟨M,S,B,L,E,g,t,w,hm,hd,hg,_,h,hc'⟩ := restricted hc
  obtain ⟨V,hchar,c,hc,y,hy,hi,hz0,hb0,hrel,_⟩ := hc'
  let _ : CharP (ResidueField V) 19 := hchar
  let z := y none
  let a := y (some (.inr false))
  let b := y (some (.inr true))
  let u : Fin 4 → V := fun i => y (some (.inl i))
  have hz' : (z:K)*c = 1 := by
    have hh : (z:K)*c^1 = emb 1 := hy none
    rwa [pow_one,map_one] at hh
  refine ⟨V,hchar,?_⟩
  by_cases hπ : residue V z = 0
  · left
    have hz : (z:K) = c⁻¹ := eq_inv_of_mul_eq_one_left hz'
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
    let P0 : V[X] := (X+C z)^9*(X-C z)^19*m+
      (C (b*3985034625)*X^19+C a*r)
    have he : P0.map V.toSubring.subtype =
        (X+C (z:K))^9*(X-C (z:K))^19*dil (z:K) 4 (M.map emb)+
        (C (emb g*(z:K)^13*3985034625)*X^19+
          C (19*emb g*(z:K)^5)*dil (z:K) 27 ((ZPoly.poly rest).map emb)) := by
      simp only [P0,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,
        Polynomial.map_X,Polynomial.map_C,Polynomial.map_sub,hmap,hr,
        map_mul V.toSubring.subtype,map_ofNat V.toSubring.subtype]
      rw [← hA,← hB]
      rfl
    rw [← he] at hs
    obtain ⟨s',q',l',e',hs'⟩ := integral_program hs
    refine ⟨z,a,b,r,m,s',q',l',e',hz0,hπ,hb0,hrel,hrc,hmm,hmd,?_,hs'⟩
    obtain ⟨i,hi⟩ := hi
    rcases i with (_|i|(_|_))
    · exact (ne_zero_of_eq_one hi hπ).elim
    · right;right
      intro hx
      have hu' : residue V (m.coeff (3-i.val)) = 1 := by rw [hmu];exact hi
      rw [← coeff_map,hx,coeff_X_pow,if_neg (by omega)] at hu'
      exact zero_ne_one hu'
    · exact .inl (ne_zero_of_eq_one hi)
    · exact .inr (.inl (ne_zero_of_eq_one hi))
  · right
    have hzu : IsUnit z := by
      by_contra hn
      exact hπ ((residue_eq_zero_iff _).mpr ((mem_maximalIdeal _).mpr hn))
    obtain ⟨k,hk⟩ := isUnit_iff_exists_inv.mp hzu
    have hzK : (z:K) ≠ 0 := by intro he;rw [he,zero_mul] at hz';exact zero_ne_one hz'
    have hkK : (k:K) = c := by
      apply mul_left_cancel₀ hzK
      rw [hz']
      change V.toSubring.subtype (z*k) = 1
      rw [hk,map_one]
    apply special_program (V:=V) hm hd hg h (k:=k) (v:=b) (u:=u)
    · rw [hkK]
      exact hy (some (.inr true))
    · intro i
      rw [hkK]
      exact hy (some (.inl i))

end MF01.Hermite19
