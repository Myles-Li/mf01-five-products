import NLA.MF01.LastIntegralUnit

/-! Choose a coefficient of minimum valuation among two polynomials
and one nonzero scalar. No discrete valuation assumption. -/
open Polynomial IsLocalRing
namespace MF01.LastGate.ContactLift
variable {K R : Type*} [Field K] [CommRing R] [IsDomain R] {V : ValuationSubring K}
local notation "π" => residue V

lemma cancel_scalar {P A : R[X]} {d : R} (hd : d≠0) (ha : A.Monic) (h : A∣C d*P) :
    A∣P := by
  by_contra hn
  have h1 : A≠1 := fun he => hn (by rw [he];exact one_dvd _)
  have h2 : C d*(P %ₘ A)≠0 :=
    mul_ne_zero (C_ne_zero.mpr hd) (mt (modByMonic_eq_zero_iff_dvd ha).mp hn)
  have h3 : A∣C d*(P %ₘ A) := by
    rw [modByMonic_eq_sub_mul_div,mul_sub]
    exact dvd_sub h (dvd_mul_of_dvd_right (dvd_mul_right _ _) _)
  have h4 := natDegree_le_of_dvd h3 h2
  rw [natDegree_C_mul hd] at h4
  exact (natDegree_modByMonic_lt P ha h1).not_ge h4

lemma least (s : Finset V) (hs : s.Nonempty) : ∃ d ∈ s, ∀ x ∈ s, d∣x := by
  let _ : LE V := ⟨fun x y => x∣y⟩
  let _ : IsTrans V (fun x y => x≤y) := ⟨fun _ _ _ => dvd_trans⟩
  obtain ⟨d,hd,hm⟩ := Finset.exists_minimal hs
  refine ⟨d,hd,fun x hx => ?_⟩
  exact ((PreValuationRing.iff_dvd_total.mp (inferInstance : PreValuationRing V)).total d x).elim
    id (fun h => hm hx h)

lemma scaled (G W : V[X]) {t : V} (ht : t≠0) :
    ∃ (d u : V) (A B : V[X]), d≠0 ∧ t=d*u ∧ G=C d*A ∧ W=C d*B ∧
      (π u≠0 ∨ A.map π≠0 ∨ B.map π≠0) := by
  classical
  let s := insert t ((G.support.image G.coeff) ∪ (W.support.image W.coeff))
  have hi : t∈s := Finset.mem_insert_self _ _
  obtain ⟨d,hd,hm⟩ := least s ⟨t,hi⟩
  obtain ⟨u,hu⟩ := hm t hi
  have hn : d≠0 := by intro he;rw [he,zero_mul] at hu;exact ht hu
  have hc (P : V[X]) (hp : P.support.image P.coeff ⊆ s) : C d∣P := by
    rw [C_dvd_iff_dvd_coeff]
    intro i
    by_cases hh : P.coeff i=0
    · rw [hh];exact dvd_zero _
    exact hm _ (hp (Finset.mem_image_of_mem _ (mem_support_iff.mpr hh)))
  obtain ⟨A,hA⟩ := hc G (fun _ h => Finset.mem_insert_of_mem (Finset.mem_union_left _ h))
  obtain ⟨B,hB⟩ := hc W (fun _ h => Finset.mem_insert_of_mem (Finset.mem_union_right _ h))
  refine ⟨d,u,A,B,hn,hu,hA,hB,?_⟩
  have nonzero (P Q : V[X]) (he : P=C d*Q) (hh : d ∈ P.support.image P.coeff) :
      Q.map π≠0 := by
    obtain ⟨i,-,h⟩ := Finset.mem_image.mp hh
    rw [he,coeff_C_mul] at h
    have h1 : Q.coeff i=1 := mul_left_cancel₀ hn (h.trans (mul_one d).symm)
    intro hz
    have hq := congrArg (fun f : (ResidueField V)[X] => f.coeff i) hz
    simp [coeff_map,h1] at hq
  rcases Finset.mem_insert.mp hd with he|he
  · have h1 : u=1 := mul_left_cancel₀ hn (hu.symm.trans (he.symm.trans (mul_one d).symm))
    exact .inl (by rw [h1,map_one];exact one_ne_zero)
  exact .inr ((Finset.mem_union.mp he).imp (nonzero _ _ hA) (nonzero _ _ hB))

end MF01.LastGate.ContactLift
