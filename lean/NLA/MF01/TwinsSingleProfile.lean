import NLA.MF01.TwinsRelative

/-! The visible late profile is unique up to the one scale x.
These equations hold over every characteristic-thirteen field. -/
open Polynomial IsLocalRing
namespace MF01.LastGate.ContactLift.Ends.Twins
open Zoom
variable {F : Type*} [Field F] {P U D : F[X]} {k : ℕ} {j : F}


variable [CharP F 13] {x b c : F}

lemma Profile.resolve (hl : Profile P U (-j)) (hs : Side 12 P U 0 (-j))
    (hj : j≠0) (h4 : (P^2).coeff 4≠0) (h5 : (P^2).coeff 5=0)
    (hx : x≠0) (hj' : j=3*x^5) (hu : rho P U=4*x^13) :
    Read P U (four 0 (-2*x^2) (4*x^3) (3*x^4)) 0 (-j) ∧
      (P^2).coeff 4=3*x^12 := by
  obtain ⟨a,b,c,d,hr,hf,ht,hh⟩ := hl.exactForm
  obtain ⟨_,ha,_,hcases⟩ := hh.resolve_right (fun h => h4 h.1)
  obtain ⟨hb,_,hd,hcc,he,_⟩ := hcases.resolve_left (fun h => neg_ne_zero.mpr hj h.2.1)
  subst a d
  have hρ := Read.left_cubic hs h5 hr hf hb hcc
  obtain ⟨hb',hc'⟩ := relative hx hcc hj' he (hρ.symm.trans hu)
  have h8 := (hf.back hb hcc).2.2
  rw [hf.twelfth,h8] at ht
  have hp := Outer.thirteen (R:=F)
  constructor
  · rw [hb',hc',show 4*(-2*x^2)^2=3*x^4 by linear_combination x^4*hp] at hr
    exact hr
  rw [ht,hb']
  linear_combination -2127*x^12*hp

lemma marked_scale {w : F} (h : Side 14 P U 0 j) (hj : j≠0) (hw : w≠0)
    (hr : rho P U= -4*w) :
    ∃ x : F, x≠0 ∧ Read P U (two x 0) 0 j ∧ j=3*x^5 ∧ rho P U=x^13 ∧
      w=3*x^13 ∧ -3*w=4*x^13 := by
  obtain ⟨a,b,hb⟩ := h.right
  have h4 : (4:F)≠0 := by rw [show (4:F)=2^2 by norm_num];exact pow_ne_zero _ two_unit13
  obtain ⟨rfl,ha,hj',hρ⟩ := Read.right_linear h hb hj
    (hr.trans_ne (mul_ne_zero (neg_ne_zero.mpr h4) hw))
  have hp := Outer.thirteen (R:=F)
  have ht : w=3*a^13 := by
    apply mul_left_cancel₀ h4
    linear_combination hr-hρ-a^13*hp
  exact ⟨a,ha,hb,hj',hρ,ht,by linear_combination -3*ht-a^13*hp⟩

end MF01.LastGate.ContactLift.Ends.Twins
