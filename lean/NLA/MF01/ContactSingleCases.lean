import NLA.MF01.ContactSingleEval
import NLA.MF01.ContactSingleLeftData
import NLA.MF01.ContactSingleRightData

/-! An extra simple root only at zero is impossible. An extra simple
root only at one forces the two remaining roots to coincide. -/
open Polynomial
namespace MF01.LastGate.ContactLift.Single
open Digits13 Digits13.Form CrossLift
variable {F : Type*} [Field F] [CharP F 13]
variable {S D B A P L E : F[X]} {u a b : F}
local notation "ι" => (algebraMap F[X] (FractionRing F[X]))
local instance : CharP (FractionRing F[X]) 13 :=
  CharP.of_ringHom_of_ne_zero ((ι).comp C) 13 (by decide)

noncomputable def quadratic (a b : F) := X^2+C a*X+C b

lemma left_case (h : Active S B D A u) (hp : Six P S B L E)
    (he : S=T F*D) (hd : D=X*quadratic a b)
    (hb : b≠0) (hr : ¬ X-1∣D) : False := by
  have hs : Assign a b (Data.tf*X₃*U) S := by
    rw [he,hd,← mul_assoc]
    simp only [Assign,Data.tf,U,ev_mul,ev_add,ev_pow,ev_X₁,ev_X₂,ev_X₃,ev_sub,ev_one,
      quadratic,T,map_add,map_mul,map_pow,map_sub,map_one]
  have hh : Assign a b leftH (HL F) := by
    simp only [Assign,leftH,HL,ev_mul,ev_pow,ev_X₃,ev_sub,ev_one,map_mul,map_pow,map_sub,map_one]
  have hx : Assign a b (X₃*(X₃-1)^14*U^2) (X*((X-1)^7*quadratic a b)^2) := by
    rw [mul_pow,← pow_mul,← mul_assoc]
    simp only [Assign,U,ev_mul,ev_add,ev_pow,ev_X₁,ev_X₂,ev_X₃,ev_sub,ev_one,
      quadratic,map_add,map_mul,map_pow,map_sub,map_one]
  have hm := Left.correct.remainder a b hh hx
  have ha := h.left_three he hd (by simpa [quadratic] using hb) hr
    (Data.length_bound a b _ Left.correct.lengths.2.2) hm
  obtain ⟨_,_,ht⟩ := h.equations
  obtain ⟨hf,hg,hz⟩ := Left.correct.vanish a b hs hh hp ht ha (by simp)
  exact Left.no_common hb hf hg hz

lemma right_case (h : Active S B D A u) (hp : Six P S B L E)
    (he : S=T F*D) (hd : D=(X-1)*quadratic a b)
    (ha : 1+a+b≠0) (hl : ¬ X∣D) : a^2=4*b := by
  by_contra hd'
  have hb : b≠0 := by
    intro hb
    apply hl
    rw [hd,X_dvd_iff,coeff_zero_eq_eval_zero]
    simp [quadratic,hb]
  have hs : Assign a b (Data.tf*(X₃-1)*U) S := by
    rw [he,hd,← mul_assoc]
    simp only [Assign,Data.tf,U,ev_mul,ev_add,ev_pow,ev_X₁,ev_X₂,ev_X₃,ev_sub,ev_one,
      quadratic,T,map_add,map_mul,map_pow,map_sub,map_one]
  have hh : Assign a b rightH (HR F) := by
    simp only [Assign,rightH,HR,ev_mul,ev_pow,ev_X₃,ev_sub,ev_one,map_mul,map_pow,map_sub,map_one]
  have hx : Assign a b (X₃^12*(X₃-1)^3*U^2) ((X-1)^3*(X^6*quadratic a b)^2) := by
    rw [mul_pow,← pow_mul,← mul_assoc,mul_comm ((X-1:F[X])^3)]
    simp only [Assign,U,ev_mul,ev_add,ev_pow,ev_X₁,ev_X₂,ev_X₃,ev_sub,ev_one,
      quadratic,map_add,map_mul,map_pow,map_sub,map_one]
  have hm := Right.correct.remainder a b hh hx
  have hh' := h.right_three he hd (by simpa [quadratic] using ha) hl
    (Data.length_bound a b _ Right.correct.lengths.2.2) hm
  obtain ⟨_,_,ht⟩ := h.equations
  have hn : ev a b 0 (X₁^2-4*X₂)≠0 := by
    rw [ev_sub,ev_pow,ev_X₁,ev_mul,ev_num,ev_X₂]
    exact sub_ne_zero.mpr hd'
  obtain ⟨hf,hg,hz⟩ := Right.correct.vanish a b hs hh hp ht hh' hn
  exact Right.no_common hb ha hf hg hz

end MF01.LastGate.ContactLift.Single
