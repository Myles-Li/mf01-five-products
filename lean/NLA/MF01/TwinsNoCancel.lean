import NLA.MF01.TwinsRho

/-! A scale-free obstruction to cancellation between the two cubic
remainders. No assumption on the residue field beyond characteristic
thirteen is needed. -/
open Polynomial IsLocalRing
namespace MF01.LastGate.ContactLift.Ends.Twins
open Zoom


variable {F : Type*} [Field F] [CharP F 13] {x b c j : F}

lemma no_cancel (hx : x≠0) (hb : b≠0) (hj : j=3*x^5)
    (he : -j=2*b*c) (hc : c^2=11*b^3) : 2*b^5*c+x^13≠0 := by
  intro hh
  have hu : 3*x^5+2*b*c=0 := by linear_combination -hj-he
  have h8 : x^8=3*b^4 := by
    apply mul_left_cancel₀ (pow_ne_zero 5 hx)
    linear_combination hh-b^4*hu
  have h10 : x^10=2*b^5 := by
    have hn : (9:F)≠0 := by
      exact_mod_cast (show ((9:ℕ):F)≠0 from fun hz => (by decide : ¬13∣9)
        ((CharP.cast_eq_zero_iff _ 13 9).mp hz))
    apply mul_left_cancel₀ hn
    linear_combination (3*x^5-2*b*c)*hu+4*b^2*hc+2*b^5*(Outer.thirteen (R:=F))
  have hv : (3*b^4)^5=(2*b^5)^4 := by rw [← h8,← h10];ring
  have hn : (227:F)≠0 := by
    exact_mod_cast (show ((227:ℕ):F)≠0 from fun hz => (by decide : ¬13∣227)
      ((CharP.cast_eq_zero_iff _ 13 227).mp hz))
  apply mul_ne_zero hn (pow_ne_zero 20 hb)
  linear_combination hv

lemma separate_cubics {P U Q W : F[X]}
    (hp : Side 12 P U 0 (-j)) (hq : Side 14 Q W 0 j) (hj : j≠0)
    (h5 : (P^2).coeff 5=0) (h4 : (P^2).coeff 4≠0) (hl : Profile P U (-j)) :
    rho P U+rho Q W≠0 := by
  obtain ⟨a,b,c,d,hr,hf,_,hh⟩ := hl.exactForm
  obtain ⟨_,ha,_,hcases⟩ := hh.resolve_right (fun h => h4 h.1)
  obtain ⟨hb,hc,hd,hcc,he,_⟩ := hcases.resolve_left (fun h => neg_ne_zero.mpr hj h.2.1)
  subst a d
  rw [Read.left_cubic hp h5 hr hf hb hcc]
  obtain ⟨a,e,ht⟩ := hq.right
  rcases Read.right_cubic hq ht hj with hz|⟨x,hx,hj',he'⟩
  · rw [hz,add_zero]
    exact mul_ne_zero (mul_ne_zero two_unit13 (pow_ne_zero 5 hb)) hc
  rw [he']
  exact no_cancel hx hb hj' he hcc

end MF01.LastGate.ContactLift.Ends.Twins
