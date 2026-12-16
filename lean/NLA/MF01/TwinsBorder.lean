import NLA.MF01.TwinsReadCuts

/-! Four coefficients at zero and at one determine a polynomial
of degree at most seven. The missing seventh row fixes the value. -/
open Polynomial IsLocalRing
namespace MF01.LastGate.ContactLift.Ends.Twins
open Zoom


variable {R : Type*} [Field R] {Z : R[X]} {w a b : R}

noncomputable def border (a b w : R) : R[X] :=
  C (a+b+20*w)*X^7+C (-4*a-3*b-70*w)*X^6+C (6*a+3*b+84*w)*X^5+
    C (-4*a-b-35*w)*X^4+C a*X^3

lemma border_shape (hd : Z.natDegree≤6) (hx : X^4∣Z-C a*X^3)
    (hy : (X-1)^4∣Z+C w-C b*(X-1)^3) :
    Z=border a b w ∧ a+b+20*w=0 := by
  have he : Z=border a b w := by
    apply Outer.agree ((monic_X.pow 4).mul ((Triple.y_monic R).pow 4)) _
      (hd.trans (by decide : 6≤7))
    · unfold border;compute_degree
    · apply coprime01.pow.mul_dvd
      · have hh : X^4∣border a b w-C a*X^3 :=
          ⟨C (a+b+20*w)*X^3+C (-4*a-3*b-70*w)*X^2+C (6*a+3*b+84*w)*X+
            C (-4*a-b-35*w),by unfold border;ring⟩
        convert dvd_sub hx hh using 1;ring
      have hh : (X-1)^4∣border a b w+C w-C b*(X-1)^3 := by
        refine ⟨C a*X^3+C b*(1+X+X^2+X^3)+C w*(1+4*X+10*X^2+20*X^3),?_⟩
        unfold border;simp only [map_add,map_mul,map_neg,map_ofNat,map_sub];ring
      convert dvd_sub hy hh using 1;ring
    rw [(monic_X.pow 4).natDegree_mul ((Triple.y_monic R).pow 4),natDegree_X_pow,deg_right]
    decide
  have hh := coeff_eq_zero_of_natDegree_lt (hd.trans_lt (by decide : 6<7))
  rw [he] at hh
  refine ⟨he,?_⟩
  simpa only [border,coeff_add,coeff_C_mul_X_pow,if_true,if_neg (by decide : (7:ℕ)≠6),
    if_neg (by decide : (7:ℕ)≠5),if_neg (by decide : (7:ℕ)≠4),if_neg (by decide : (7:ℕ)≠3),add_zero] using hh

end MF01.LastGate.ContactLift.Ends.Twins
