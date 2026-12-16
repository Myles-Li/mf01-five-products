import NLA.MF01.ContactLiftScale

/-! Take a single scale for the corrected gap, the value,
the first two left coefficients, the first right coefficient,
and the sum of the thirteenth coefficients. -/
open Polynomial IsLocalRing
namespace MF01.LastGate.ContactLift.Pair
variable {K : Type*} [Field K] {V : ValuationSubring K}
local notation "π" => residue V

lemma next_scale (G : V[X]) (f g h r : V) {θ : V} (ht : θ≠0) :
    ∃ (δ u a b c s : V) (A : V[X]), δ≠0 ∧ θ=δ*u ∧ f=δ*a ∧ g=δ*b ∧ h=δ*c ∧
      r=δ*s ∧ G=C δ*A ∧
      (π u≠0 ∨ π a≠0 ∨ π b≠0 ∨ π c≠0 ∨ π s≠0 ∨ A.map π≠0) := by
  classical
  let M := insert θ (insert f (insert g (insert h (insert r (G.support.image G.coeff)))))
  obtain ⟨δ,hδ,hm⟩ := least M ⟨θ,by simp [M]⟩
  obtain ⟨u,hu⟩ := hm θ (by simp [M])
  obtain ⟨a,ha⟩ := hm f (by simp [M])
  obtain ⟨b,hb⟩ := hm g (by simp [M])
  obtain ⟨c,hc⟩ := hm h (by simp [M])
  obtain ⟨s,hs⟩ := hm r (by simp [M])
  have hd : δ≠0 := fun he => ht (by rw [hu,he,zero_mul])
  have hA : C δ∣G := by
    rw [C_dvd_iff_dvd_coeff]
    intro i
    by_cases h0 : G.coeff i=0
    · rw [h0];exact dvd_zero _
    apply hm
    simp only [M,Finset.mem_insert]
    exact .inr (.inr (.inr (.inr (.inr (Finset.mem_image_of_mem _
      (mem_support_iff.mpr h0))))))
  obtain ⟨A,hA⟩ := hA
  refine ⟨δ,u,a,b,c,s,A,hd,hu,ha,hb,hc,hs,hA,?_⟩
  have survives (x y : V) (hx : x=δ*y) (he : δ=x) : π y≠0 := by
    have hy : y=1 := mul_left_cancel₀ hd (hx.symm.trans (he.symm.trans (mul_one δ).symm))
    rw [hy,map_one]
    exact one_ne_zero
  simp only [M,Finset.mem_insert] at hδ
  rcases hδ with h|h|h|h|h|h
  · exact .inl (survives _ _ hu h)
  · exact .inr (.inl (survives _ _ ha h))
  · exact .inr (.inr (.inl (survives _ _ hb h)))
  · exact .inr (.inr (.inr (.inl (survives _ _ hc h))))
  · exact .inr (.inr (.inr (.inr (.inl (survives _ _ hs h)))))
  right;right;right;right;right
  obtain ⟨i,-,hi⟩ := Finset.mem_image.mp h
  have h0 := survives (G.coeff i) (A.coeff i) (by rw [hA,coeff_C_mul]) hi.symm
  intro he
  exact h0 (by rw [← coeff_map,he,coeff_zero])

lemma later {d δ : V} {A B : V[X]} (hd : d≠0) (hδ : δ≠0)
    (he : C d*B=C δ*A) (ha : A.map π≠0) (hb : B.map π=0) :
    ∃ k : V, k≠0 ∧ π k=0 ∧ δ=d*k := by
  have hn : ¬δ∣d := by
    rintro ⟨v,hv⟩
    rw [hv,map_mul,mul_assoc] at he
    have hh := mul_left_cancel₀ (C_ne_zero.mpr hδ) he
    exact ha (by rw [← hh,Polynomial.map_mul,hb,mul_zero])
  obtain ⟨k,hk⟩ := ((PreValuationRing.iff_dvd_total.mp
    (inferInstance : PreValuationRing V)).total δ d).resolve_left hn
  refine ⟨k,fun hh => hδ (by rw [hk,hh,mul_zero]),?_,hk⟩
  rw [hk,map_mul,mul_assoc] at he
  have hh := mul_left_cancel₀ (C_ne_zero.mpr hd) he
  rw [hh,Polynomial.map_mul,Polynomial.map_C] at hb
  exact C_eq_zero.mp ((mul_eq_zero.mp hb).resolve_right ha)

end MF01.LastGate.ContactLift.Pair
