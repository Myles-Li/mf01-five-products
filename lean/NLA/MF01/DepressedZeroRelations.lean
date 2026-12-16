import NLA.MF01.LastCenterRed

/-! Scalar consequences when θ is nonzero and the gap starts at zero.
    No field extension is needed for the normalization s=d/b²+3. -/
open Polynomial
namespace MF01.LastGate.Depressed
variable {F : Type*} [Field F] [CharP F 13] {T Y A G : F[X]} {θ lam : F}

lemma Data.zero_relations (h : Data T Y A G θ lam) (ht : θ≠0) (hg : G.coeff 0=0) :
    Relations (T.coeff 2) (T.coeff 3) (T.coeff 4) (T.coeff 5) (T.coeff 6) 1 0 := by
  simpa only [hg,zero_div] using h.relations.normal ht

namespace Zero
variable {b c d e f s : F}

lemma nz6 : (6:F)≠0 := by
  exact_mod_cast (show ((6:ℕ):F)≠0 from fun h =>
    (by decide : ¬13∣6) ((CharP.cast_eq_zero_iff F 13 _).mp h))

lemma lines (r : Relations b c d e f 1 0) :
    f=6*b^3+2*b*d-3*c^2 ∧ b*e=b^2*c-2*c*d := by
  obtain ⟨ha,hb,-⟩ := r
  rw [balance,mul_zero,zero_add,mul_one] at ha
  rw [moment,mul_zero,zero_add,mul_one] at hb
  constructor
  · linear_combination 4*ha+(f-2*b^3-2*b*d-c^2)*(zero13 (F:=F))
  linear_combination 5*hb+(2*b*e-2*b^2*c-c*d)*(zero13 (F:=F))

lemma at_zero (r : Relations 0 c d e f 1 0) : c=0 ∧ f=0 ∧ d*e=0 := by
  obtain ⟨hf,he⟩ := lines r
  have hn := r.nine
  simp only [ninthC,zero_pow (by decide : 3≠0),zero_pow (by decide : 2≠0),
    mul_zero,zero_mul,add_zero,zero_add,sub_zero] at hf he hn
  have hc : c=0 := by
    by_contra h
    have hd : d=0 := by
      apply mul_left_cancel₀ (mul_ne_zero (two_unit13 (F:=F)) h)
      linear_combination he
    rw [hd,zero_mul] at hn
    apply mul_ne_zero (nz6 (F:=F)) (pow_ne_zero 3 h)
    linear_combination hn+c*hf
  rw [hc] at hf hn
  simp only [zero_pow (by decide : 3≠0),zero_pow (by decide : 2≠0),
    mul_zero,zero_mul,zero_sub,sub_zero,neg_eq_zero] at hf hn
  exact ⟨hc,hf,hn⟩

lemma third (r : Relations b c d e f 1 0) (hc : c≠0) :
    -2*b^4-3*b^2*d+6*b*c^2+2*d^2=0 := by
  obtain ⟨hf,he⟩ := lines r
  have hn := r.nine
  unfold ninthC at hn
  apply mul_left_cancel₀ hc
  linear_combination b*hn+b*c*hf+(4*b^2+d)*he+(b^4*c-b^2*c*d)*(zero13 (F:=F))

lemma scale (r : Relations b c d e f 1 0) (hb : b≠0) (hc : c≠0) :
    ∃ s : F, c^2=b^3*(-2-4*s+4*s^2) ∧ d=b^2*(s-3) ∧
    e=b*c*(-6-2*s) ∧ f=b^3*(6+s+s^2) := by
  let s := d/b^2+3
  have hd : d=b^2*(s-3) := by
    rw [show s=d/b^2+3 from rfl,add_sub_cancel_right,mul_div_cancel₀ _ (pow_ne_zero 2 hb)]
  obtain ⟨hf,he⟩ := lines r
  have ht := third r hc
  rw [hd] at hf he ht
  have hq : c^2=b^3*(-2-4*s+4*s^2) := by
    apply mul_left_cancel₀ (mul_ne_zero nz6 hb)
    linear_combination ht+b^4*(-1+3*s-2*s^2)*(zero13 (F:=F))
  refine ⟨s,hq,hd,?_,?_⟩
  · apply mul_left_cancel₀ hb
    linear_combination he+b^2*c*(zero13 (F:=F))
  linear_combination hf-3*hq+b^3*(s-s^2)*(zero13 (F:=F))

end Zero
end MF01.LastGate.Depressed
