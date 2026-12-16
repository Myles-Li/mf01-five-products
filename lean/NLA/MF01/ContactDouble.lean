import NLA.MF01.ContactPencil
import NLA.MF01.ContactSingleEval
import NLA.MF01.ContactDoubleAffine
import NLA.MF01.ContactDoubleInfinity

/-! Exclude the two t²-2t+7 roots of the first family. The affine
chart and its point at infinity use the same two row tests. -/
open Polynomial
namespace MF01.LastGate.ContactLift.Double
open Single CrossLift Digits13 Digits13.Form
variable {F : Type*} [Field F] [CharP F 13]
variable {P S B D A L E : F[X]} {u t : F}
local notation "ι" => (algebraMap F[X] (FractionRing F[X]))
local instance : CharP (FractionRing F[X]) 13 :=
  CharP.of_ringHom_of_ne_zero ((ι).comp C) 13 (by decide)

lemma no_div {m : Model} {s h r disc f g z : Form}
    (hc : m.Correct s h r disc f g z) (hd : m.d=[]) {a b : F} {N : F[X]}
    (hr : Assign a b r N) : N=poly a b m.n := by
  have he := hc.rem.eq (ι (C a)) (ι (C b)) (ι X)
  unfold Assign at hr
  rw [hr,hd,show stk []=0 by rfl,ev_add,ev_mul,ev_zero,mul_zero,zero_add,eval_stk] at he
  exact IsFractionRing.injective F[X] (FractionRing F[X]) he

lemma s_model (he : S=T F*D) (hd : D=X^2*(X+C t)) (b : F) :
    Assign t b (Data.tf*X₃^2*(X₃+X₁)) S := by
  rw [he,hd,← mul_assoc]
  simp only [Assign,Data.tf,T,map_add,map_sub,map_mul,map_pow,map_one,
    ev_mul,ev_pow,ev_sub,ev_add,ev_X₁,ev_X₃,ev_one]

lemma h_model (t b : F) : Assign t b (X₃^3*(X₃-1)^7) (H3 F) := by
  simp only [Assign,H3,map_sub,map_mul,map_pow,map_one,ev_mul,ev_pow,ev_sub,ev_X₃,ev_one]

theorem exclude (h : Active S B D A u) (hp : Six P S B L E)
    (he : S=T F*D) (hd : D=X^2*(X+C t)) (ht : t^2-2*t+7=0) : False := by
  obtain ⟨_,_,hL⟩ := h.equations
  rcases h.double_left he hd ht with ⟨b,ha⟩|ha
  · have hr : Assign t b (X₃^4*(X₃-1)^7*(1+X₂*X₃)) (H4 b) := by
      simp only [Assign,H4,map_sub,map_mul,map_add,map_pow,map_one,
        ev_mul,ev_pow,ev_sub,ev_add,ev_X₂,ev_X₃,ev_one]
    rw [no_div Affine.correct rfl hr] at ha
    obtain ⟨-,hg,hz⟩ := Affine.correct.vanish t b (s_model he hd b)
      (h_model t b) hp hL ha (by simp)
    exact Affine.no_common ht hg hz
  have hr : Assign t 0 (X₃^5*(X₃-1)^7) (HL F) := by
    simp only [Assign,HL,map_sub,map_mul,map_pow,map_one,ev_mul,ev_pow,ev_sub,ev_X₃,ev_one]
  rw [no_div Infinity.correct rfl hr] at ha
  obtain ⟨-,hg,hz⟩ := Infinity.correct.vanish t 0 (s_model he hd 0)
    (h_model t 0) hp hL ha (by simp)
  exact Infinity.no_common ht hg hz

end MF01.LastGate.ContactLift.Double
