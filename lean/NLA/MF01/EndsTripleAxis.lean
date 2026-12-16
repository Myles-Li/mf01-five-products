import NLA.MF01.EndsTripleRows
import NLA.MF01.ContactConic

/-! The two linear functionals vanishing on the remainder give
a nonsingular binary test for the projected quotient square. -/
open Polynomial
namespace MF01.LastGate.ContactLift.Ends.Triple
variable {F : Type*} [Field F] [CharP F 13]
variable {S B A L E J Q : F[X]} {u z : F}

lemma binary (h1 : 6*z^2-z*u+(10*z^2+3*z*u)=0)
    (h2 : 3*z^2+10*z*u+4*u^2=10*z^2+3*z*u) : u=0 ∧ z=0 := by
  have hp := Outer.thirteen (R:=F)
  have hm : z*(3*z+2*u)=0 := by linear_combination h1-z^2*hp
  have hz : z=0 := by
    rcases mul_eq_zero.mp hm with hz|hh
    · exact hz
    have hn : (34:F)≠0 := by
      exact_mod_cast (show ((34:ℕ):F)≠0 from fun h => (by decide : ¬13∣34)
        ((CharP.cast_eq_zero_iff _ 13 _).mp h))
    have he : 34*z^2=0 := by
      linear_combination -4*h2+(2*z+8*u)*hh
    exact sq_eq_zero_iff.mp ((mul_eq_zero.mp he).resolve_left hn)
  have he : (2*u)^2=0 := by rw [hz] at h2;linear_combination h2
  exact ⟨(mul_eq_zero.mp (sq_eq_zero_iff.mp he)).resolve_left two_unit13,hz⟩

lemma not_axis (hb : B=oct F) (h : Tail S B A L E) (hn : A≠0)
    (hx : X^6∣A) (hy : (X-1)^4∣A+C u) : ¬axis B (L^2) := by
  obtain ⟨h6,h5,hs⟩ := read_q hb h hx hy
  intro ha
  rw [axis,h6,h5,hs] at ha
  obtain ⟨hu,hz⟩ := binary ha.1 ha.2
  obtain ⟨h1,h2,h3⟩ := read_l hb h hx hy
  rw [hu,mul_zero] at h1 h2
  rw [hz,mul_zero] at h3
  have hl : L=0 := by
    ext i
    rw [coeff_zero]
    by_cases hi : 4 < i
    · exact coeff_eq_zero_of_natDegree_lt (h.degL.trans_lt hi)
    have h0 := h.zeroL
    interval_cases i <;> assumption
  have he := remainder hb h hx hy
  rw [hu,map_zero,zero_mul,rem8,sub_eq_zero] at he
  have hq := X_pow_dvd_iff.mp (quotient hb h hx hy) 0 (by decide)
  rw [hu,hl,zero_add,map_zero,zero_mul,sub_zero,coeff_C_zero] at hq
  exact hn (by rw [h.equation,hl,mul_zero,zero_add,he,hq,map_zero,zero_mul])

lemma force_axis (hr : Quarter.Relation B J E Q) (he : axis B E)
    (hn : project B E .fifth≠0) (hq : ¬axis B Q) : axis B J := by
  obtain ⟨a,b,c,hnz,hac,h⟩ := hr
  obtain ⟨he1,he2⟩ := he
  have h6 := h .sixth
  have h5 := h .fifth
  have hs := h .skew
  by_cases ha : a=0
  · rw [ha] at h6 h5 hs
    have hc : c≠0 := by
      intro hc
      have hb := (hnz.resolve_left (not_not.mpr ha)).resolve_right (not_not.mpr hc)
      apply mul_ne_zero (mul_ne_zero two_unit13 hb) hn
      rw [hc] at h5
      linear_combination -h5
    exfalso
    apply hq
    constructor
    · apply mul_left_cancel₀ hc
      linear_combination h6+h5+2*b*he1
    apply mul_left_cancel₀ hc
    linear_combination hs-h5+2*b*he2
  have hc := (mul_eq_zero.mp hac).resolve_left ha
  rw [hc] at h6 h5 hs
  constructor
  · apply mul_left_cancel₀ ha
    linear_combination h6+h5+2*b*he1
  apply mul_left_cancel₀ ha
  linear_combination hs-h5+2*b*he2

end MF01.LastGate.ContactLift.Ends.Triple
