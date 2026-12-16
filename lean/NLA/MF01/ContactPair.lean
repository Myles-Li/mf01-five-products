import NLA.MF01.ContactDouble
import NLA.MF01.ContactPairLines
import NLA.MF01.ContactPairRank
import NLA.MF01.ContactPairLeft
import NLA.MF01.ContactPairRight
import NLA.MF01.ContactPairInfinity

/-! Over the entire quadratic parameter locus and any residue field,
the normalized gap is proportional to the sextic, with no value term. -/
open Polynomial
namespace MF01.LastGate.ContactLift.Pair
open Single CrossLift Digits13 Digits13.Form
variable {F : Type*} [Field F] [CharP F 13]
variable {P S B D A L E : F[X]} {u t : F}
local notation "ι" => (algebraMap F[X] (FractionRing F[X]))
local instance : CharP (FractionRing F[X]) 13 :=
  CharP.of_ringHom_of_ne_zero ((ι).comp C) 13 (by decide)

lemma s_model (he : S=T F*D) (hd : D=X*(X-1)*(X-C (t+1))) (b : F) :
    Assign t b (Data.tf*(X₃*(X₃-1)*(X₃-(X₁+1)))) S := by
  rw [he,hd]
  simp only [Assign,Data.tf,T,map_add,map_sub,map_mul,map_pow,map_one,
    ev_mul,ev_pow,ev_sub,ev_add,ev_X₁,ev_X₃,ev_one]

lemma h_model (t b : F) : Assign t b (X₃^5*(X₃-1)^6) (H F) := by
  simp only [Assign,H,map_sub,map_mul,map_pow,map_one,ev_mul,ev_pow,ev_sub,ev_X₃,ev_one]

lemma hl_model (t b : F) : Assign t b (X₃^5*(X₃-1)^7) (HL F) := by
  simp only [Assign,HL,map_sub,map_mul,map_pow,map_one,ev_mul,ev_pow,ev_sub,ev_X₃,ev_one]

theorem force_base (h : Active S B D A u) (hc : Levels A u t) (hp : Six P S B L E)
    (he : S=T F*D) (hd : D=X*(X-1)*(X-C (t+1))) (ht : t^2-2*t+7=0) :
    ∃ z, z≠0 ∧ A=C z*base t := by
  obtain ⟨_,_,hL⟩ := h.equations
  have hz : A≠0 := by simpa using h.variable_gap 0
  rcases cases_of_levels hc h.degree hz with ⟨b,ha⟩|⟨b,ha⟩|ha|⟨b,ha⟩|ha
  · have hr : Assign t b (((X₃*(X₃-1)^3*(X₃-(X₁+1))^2)*X₃^4*(15-24*X₃+10*X₃^2))+X₂*(X₃^6*(X₃-1)^6))
        (W t+C b*HR F) := by
      simp only [Assign,HR,W,base,map_sub,map_mul,map_add,map_pow,map_one,map_ofNat,
        ev_mul,ev_pow,ev_sub,ev_add,ev_num _ _ _ 15,ev_num _ _ _ 24,ev_num _ _ _ 10,
        ev_X₁,ev_X₂,ev_X₃,ev_one]
    rw [Double.no_div Left.correct rfl hr] at ha
    obtain ⟨-,hg,hr'⟩ := Left.correct.vanish t b (s_model he hd b)
      (h_model t b) hp hL ha (by simp)
    exact (Left.no_common ht hg hr').elim
  · have hr : Assign t b (((X₃*(X₃-1)^3*(X₃-(X₁+1))^2)*X₃^4*(15-24*X₃+10*X₃^2))-(X₃*(X₃-1)^3*(X₃-(X₁+1))^2)+X₂*(X₃^6*(X₃-1)^6))
        (W t-base t+C b*HR F) := by
      simp only [Assign,HR,W,base,map_sub,map_mul,map_add,map_pow,map_one,map_ofNat,
        ev_mul,ev_pow,ev_sub,ev_add,ev_num _ _ _ 15,ev_num _ _ _ 24,ev_num _ _ _ 10,
        ev_X₁,ev_X₂,ev_X₃,ev_one]
    rw [Double.no_div Right.correct rfl hr] at ha
    obtain ⟨-,hg,hr'⟩ := Right.correct.vanish t b (s_model he hd b)
      (h_model t b) hp hL ha (by simp)
    exact (Right.no_common ht hg hr').elim
  · have hr : Assign t 0 ((X₃^6*(X₃-1)^6))
        (HR F) := by
      simp only [Assign,HR,map_mul,map_sub,map_pow,map_one,ev_mul,ev_sub,ev_pow,ev_X₃,ev_one]
    rw [Double.no_div Infinity.correct rfl hr] at ha
    obtain ⟨-,hg,hr'⟩ := Infinity.correct.vanish t 0 (s_model he hd 0)
      (h_model t 0) hp hL ha (by simp)
    exact (Infinity.no_common ht hg hr').elim
  · have hr : Assign t b (((X₃*(X₃-1)^3*(X₃-(X₁+1))^2)*X₃^4*(15-24*X₃+10*X₃^2))-20*X₃^5*(X₃-1)^6*X₁*(X₁-2*(X₃-1))+X₂*(X₃*(X₃-1)^3*(X₃-(X₁+1))^2))
        (Wplus t+C b*base t) := by
      simp only [Assign,Wplus,W,base,map_sub,map_mul,map_add,map_pow,map_one,map_ofNat,
        ev_mul,ev_pow,ev_sub,ev_add,ev_num _ _ _ 15,ev_num _ _ _ 24,ev_num _ _ _ 10,
        ev_num _ _ _ 20,ev_num _ _ _ 2,ev_X₁,ev_X₂,ev_X₃,ev_one]
    rw [Double.no_div Strong.correct rfl hr] at ha
    obtain ⟨-,hg,hr'⟩ := Strong.correct.vanish t b (s_model he hd b)
      (hl_model t b) hp hL ha (by simp)
    exact (Strong.no_common ht hg hr').elim
  have hb := Strong.correct.octic t 0 (s_model he hd 0) hp
  have hn := natDegree_eq_of_le_of_coeff_ne_zero hp.degB (hp.topB.trans_ne one_ne_zero)
  rw [hb] at hn hL
  exact only_base (Strong.correct.columns t 0 (hl_model t 0)) hn ha hL (rank ht)

omit [CharP F 13] in
lemma value_zero (hc : Levels A u t) {z : F} (ha : A=C z*base t) : u=0 := by
  obtain ⟨y,hy⟩ := hc.right
  obtain ⟨Q,hQ⟩ := hy
  have he := congrArg (eval (1:F)) hQ
  simpa [ha,base] using he

end MF01.LastGate.ContactLift.Pair
