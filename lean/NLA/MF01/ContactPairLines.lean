import NLA.MF01.ContactPairCRT

/-! The two finite pencils share the same member at infinity.
In the improved right contact the exceptional member is different. -/
open Polynomial
namespace MF01.LastGate.ContactLift.Pair
variable {F : Type*} [Field F] [CharP F 13] {t u : F} {A : F[X]}

theorem cases_of_levels (h : Levels A u t) (ha : A.natDegree≤12) (hz : A≠0) :
    (∃ b : F, Three (H F) (W t+C b*HR F) A) ∨
    (∃ b : F, Three (H F) (W t-base t+C b*HR F) A) ∨
    Three (H F) (HR F) A ∨
    (∃ b : F, Three (HL F) (Wplus t+C b*base t) A) ∨
    Three (HL F) (base t) A := by
  obtain ⟨⟨x,hx⟩,⟨y,hy⟩,hl|hr|⟨v,hv⟩⟩ := h
  · have hl' : X^5∣A-C 0*base t := by simpa using hl
    have hd := interpolate (by decide) hl' hy W0 W1
    have hq : H F∣A+C u*J F-C y*W t := by simpa [H] using hd
    rcases line ha degW hz hq with h|h
    · exact .inl h
    exact .inr (.inr (.inl h))
  · have hr' : (X-1)^6∣A+C u-C 0*base t := by simpa using hr
    have hd := interpolate (by decide) hx hr' W0 W1
    have hq : H F∣A+C u*J F-C (-x)*(W t-base t) := by
      unfold H
      convert hd using 1
      rw [zero_sub,map_neg]
      ring
    right
    have hn : (W t-base t).natDegree≤12 :=
      (natDegree_sub_le _ _).trans (max_le degW (degBase.trans (by decide)))
    rcases line ha hn hz hq with h|h
    · exact .inl h
    exact .inr (.inl h)
  right;right;right
  have hd := interpolate (by decide) hx hv V0 V1
  by_cases he : v-x=0
  · right
    apply combine (c:=x) (u:=u) degHL ha (degBase.trans (by decide)) hz
    simpa [HL,he] using hd
  left
  refine ⟨x/(v-x),combine (c:=v-x) (u:=u) degHL ha
    (natDegree_add_le_of_degree_le degV ((natDegree_C_mul_le _ _).trans
      (degBase.trans (by decide)))) hz ?_⟩
  rw [mul_add,← mul_assoc (C (v-x)),← map_mul,mul_div_cancel₀ _ he]
  exact hd

end MF01.LastGate.ContactLift.Pair
