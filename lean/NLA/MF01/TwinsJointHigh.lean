import NLA.MF01.TwinsJointLinks

/-! The right fifth row is precisely the missing slope.
The remaining four high rows become linear functions of two parameters. -/
open Polynomial IsLocalRing
namespace MF01.LastGate.ContactLift.Ends.Twins
open Zoom
variable {F : Type*} [Field F] {M N L : F[X]} {a b d : F}


lemma joint_slope (h : (X-1)^8∣X*(X-1)^4*L-N) (h5 : (taylor 1 N).coeff 5=0)
    (hl : L=C a*(X^2*(X-1)^2)+C b*(X*(X-1))+C d*(1-X)) : b=d := by
  rw [read_right_short h 1 (by decide),hl] at h5
  have he : (X+1)*taylor 1 (C a*(X^2*(X-1)^2)+C b*(X*(X-1))+C d*(1-X))=
      X^2*(C a*(X+1)^3+C b*(X+2)-C d)+C (b-d)*X := by
    simp only [map_add,taylor_mul,taylor_C,taylor_pow,taylor_X,taylor_one,map_sub,
      map_one,add_sub_cancel_right]
    ring
  rw [he,coeff_add,X_pow_dvd_iff.mp (dvd_mul_right (X^2) _) 1 (by decide),
    zero_add,coeff_C_mul,coeff_X_one,mul_one,sub_eq_zero] at h5
  exact h5

lemma joint_high (hl : X^8∣(1-X)*X^4*L-M)
    (hr : (X-1)^8∣X*(X-1)^4*L-N)
    (he : L=(X-1)^2*(C a*X^2+C d)) :
    M.coeff 5= -3*d ∧ M.coeff 6=a+3*d ∧ M.coeff 7= -3*a-d ∧
    (taylor 1 N).coeff 6=a+d ∧ (taylor 1 N).coeff 7=3*a+d := by
  have hx : (1-X)*L=C d+C (-3*d)*X+C (a+3*d)*X^2+C (-3*a-d)*X^3+
      C (3*a)*X^4-C a*X^5 := by
    rw [he];simp only [map_add,map_sub,map_mul,map_ofNat,map_neg];ring
  have hy : (X+1)*taylor 1 L=C (a+d)*X^2+C (3*a+d)*X^3+C (3*a)*X^4+C a*X^5 := by
    rw [he]
    simp only [map_add,map_mul,taylor_mul,taylor_C,taylor_pow,taylor_X,taylor_one,map_sub,
      map_one,add_sub_cancel_right,map_ofNat]
    ring
  rw [read_left_short hl 1 (by decide),read_left_short hl 2 (by decide),
    read_left_short hl 3 (by decide),read_right_short hr 2 (by decide),
    read_right_short hr 3 (by decide),hx,hy]
  simp only [coeff_add,coeff_sub,coeff_C_mul,coeff_C,coeff_X_pow,coeff_X]
  norm_num

end MF01.LastGate.ContactLift.Ends.Twins
