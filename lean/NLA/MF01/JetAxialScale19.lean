import NLA.MF01.JetAxialChart19

open IsLocalRing
namespace MF01.Hermite19.Jets.Axis
open JetRadix Axial

variable {V : ValuationSubring K}
local notation "π" => residue V

lemma cutoff {H d : V} (hH : π H=0) (nd : d≠0) :
    ∃ I : Ideal V, H ∈ I ∧ smaller d ≤ I ∧ (∀ r ∈ I, π r=0) ∧
      (d ∈ I → ∀ r ∈ I, H∣r) := by
  by_cases h : H∣d
  · refine ⟨Ideal.span {H},Ideal.mem_span_singleton.mpr (dvd_refl H),?_,?_,
      fun _ _ hr => Ideal.mem_span_singleton.mp hr⟩
    · intro r hr
      obtain ⟨u,hu,_⟩ := (show layer d r 0 from hr)
      exact Ideal.mem_span_singleton.mpr (h.trans ⟨u,hu⟩)
    intro r hr
    obtain ⟨u,hu⟩ := Ideal.mem_span_singleton.mp hr
    rw [hu,map_mul,hH,zero_mul]
  obtain ⟨l,hl,rl⟩ := reverse_divisor h
  refine ⟨smaller d,show layer d H 0 from ⟨l,hl,rl⟩,le_rfl,?_,?_⟩
  · intro r hr
    obtain ⟨u,hu,ru⟩ := (show layer d r 0 from hr)
    rw [hu,map_mul,ru,mul_zero]
  intro hd
  obtain ⟨u,hu,ru⟩ := (show layer d d 0 from hd)
  exact (nonzero_normal nd rfl hu ru).elim

namespace Case
variable (g : Case V) {d H : V} {I : Ideal V}
local notation "f" => Ideal.Quotient.mk I

lemma inner_fit (hd : smaller d ≤ I) (hb : d∣g.b) (hz : d∣g.z^57) :
    Negligible ((f g.z)^19) (f g.b) 0 3 := by
  intro i j k hi
  by_cases hk : k=0
  · rw [hk,pow_zero,mul_one,← map_pow,← map_pow,← map_pow,← map_mul,← pow_mul]
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    apply hd
    by_cases hj : j=0
    · rw [hj,pow_zero,mul_one]
      exact layer.power g.rz (by omega : 57 < 19*i) 1 (mul_one _).symm hz
    by_cases hj' : 1<j
    · exact layer.power g.rb hj' _ (mul_comm _ _) (by simpa using hb)
    obtain ⟨u,hu⟩ := hb
    change layer d _ 0
    rw [show j=1 by omega,pow_one,hu]
    exact ⟨g.z^(19*i)*u,by ring,by simp [g.rz,zero_pow (by omega : 19*i≠0)]⟩
  rw [zero_pow hk,mul_zero]

lemma fit (hd : smaller d ≤ I) (hb : d∣g.b) (hz : d∣g.z^57)
    (h8 : EvenNegligible (f g.z) (f g.a) 8) :
    ∃ t, Fits (f g.z) (f g.a) (f g.b) t := by
  have h9 : EvenNegligible (f g.z) (f g.a) 9 := by
    refine ⟨fun i j h => h8.1 i j (by omega),?_⟩
    rw [pow_succ,← mul_assoc,h8.2,zero_mul]
  obtain ⟨t,ht,hh⟩ := Truncated19.choose_common [g.z^19,g.b] (by simp)
  refine ⟨f t,h9,g.inner_fit hd hb hz,?_,?_,?_,map_dvd f (hh _ (by simp))⟩
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl|rfl
    · rw [map_pow,show (f g.z)^19*f g.z*19=(19*(f g.z)^(8+1))*(f g.z)^11 by ring,h8.2,zero_mul]
    have he : f (g.b*g.z)=0 := by
      apply Ideal.Quotient.eq_zero_iff_mem.mpr
      apply hd
      obtain ⟨u,hu⟩ := hb
      exact show layer d _ 0 from ⟨u*g.z,by rw [hu,mul_assoc],by rw [map_mul,g.rz,mul_zero]⟩
    rw [← map_mul,he,zero_mul]
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl|rfl
    · rw [map_pow]
      simpa only [pow_one] using h8.1 19 1 (by decide) (by decide)
    rw [← map_mul]
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    apply hd
    obtain ⟨u,hu⟩ := hb
    exact show layer d _ 0 from ⟨u*g.a,by rw [hu,mul_assoc],by rw [map_mul,g.ra,mul_zero]⟩
  rw [← map_pow]
  exact map_dvd f (hh _ (by simp))

lemma force (hH : π H=0)
    (ha : ∀ i j : ℕ, 8 < i+j → 0<j → H∣g.z^i*g.a^j)
    (hz : H∣19*g.z^9) : H∣g.b ∧ H∣quintic g.z g.a := by
  obtain ⟨d,hd,hh⟩ := Truncated19.choose_common [g.b,g.z^57,H] (by simp)
  have nd : d≠0 := by
    intro he
    have hu := hh (g.z^57) (by simp)
    rw [he,zero_dvd_iff] at hu
    exact pow_ne_zero _ g.nz hu
  obtain ⟨J,hJ,hL,hπ,hdiv⟩ := cutoff hH nd
  have zero {r : V} (hr : H∣r) : Ideal.Quotient.mk J r=0 := by
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    obtain ⟨x,hx⟩ := hr
    rw [hx]
    exact J.mul_mem_right _ hJ
  have h8 : EvenNegligible (Ideal.Quotient.mk J g.z) (Ideal.Quotient.mk J g.a) 8 := by
    constructor
    · intro i j hi hj
      simpa only [map_mul,map_pow] using zero (ha i j hi hj)
    simpa only [map_mul,map_pow,map_ofNat] using zero hz
  obtain ⟨h1,h2,h3⟩ := g.constraints J hπ h8 (g.fit hL (hh _ (by simp)) (hh _ (by simp)) h8)
  have hd' : d ∈ J := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl|rfl|rfl
    · exact h1
    · exact h2
    exact hJ
  exact ⟨hdiv hd' _ h1,hdiv hd' _ h3⟩

end Case
end MF01.Hermite19.Jets.Axis
