import NLA.MF01.TwinsRightSums

/-! First octic correction and the two reduced jets at one.
The left quartic's subleading coefficient vanishes. -/
open Polynomial IsLocalRing
namespace MF01.LastGate.ContactLift.Ends.Twins
open Zoom
variable {V : ValuationSubring AlgClosureReal} {c : IntegralUnit V 12 14}
local notation "π" => residue V
variable {f : Frame c} {g : Blocks f} {r : Roots g}
variable {z : Chart r} {H j : ResidueField V} {I Z Q : V[X]} {w : V}
variable {x : ResidueField V} {L : V[X]}
variable {a β η : V}


lemma slope_four {F : Type*} [Field F] {P U D : F[X]} {H j : F}
    (h : Read P U D H j) (hd : D.coeff 0=1) : U.coeff 3=10*D.coeff 1 := by
  have hh := coeff_dvd_sub h.quartic (by decide : 1<5)
  rw [coeff_reflect,revAt_le (by decide : 1≤4),power_first 10 hd,Nat.cast_ofNat] at hh
  exact hh

lemma Single.correction (s : Single z j I w x L) :
    ∃ N : V[X], c.B=X^4*(X-1)^4+C z.t*N ∧ N.map π=C (10*x)*(X^4*(X-1)^3) := by
  obtain ⟨N,hb,hn⟩ := z.bothB
  have hl := slope_four s.left (by simp [four,two,coeff_one])
  have hr := slope_four s.right (by simp [two,coeff_one])
  have hL (a b c d : ResidueField V) : (four a b c d).coeff 1=a := by
    norm_num [four,two,coeff_one,coeff_C_mul_X,coeff_C_mul_X_pow]
  have hR (a : ResidueField V) : (two a 0).coeff 1=a := by
    norm_num [two,coeff_one,coeff_C_mul_X,coeff_C_mul_X_pow]
  rw [hL,mul_zero] at hl
  rw [hR] at hr
  refine ⟨N,hb,?_⟩
  rw [hn,hl,hr,map_zero,zero_mul,zero_add]

variable [CharP (ResidueField V) 13]
lemma Single.right_images (s : Single z j I w x L) (h : LastTest z H j I Z Q w) :
    (taylor 1 L).map π=C (4*x^12)*(X^2*((X+1)^2+4)) ∧
    ((taylor 1 Z).map π).coeff 4=9*x^13 ∧ ((taylor 1 Z).map π).coeff 5=10*x^13 := by
  rw [map_taylor,map_taylor,map_one,h.full.image,s.leftThird,s.rightThird,s.value]
  refine ⟨?_,right_border (x^13)⟩
  have hl : L.map π=C (4*x^12)*((X-1)^2*(X^2+4)) := by
    rw [s.data.leading,s.leftFourth]
    have hp := congrArg (C : ResidueField V →+* (ResidueField V)[X])
      (Outer.thirteen (R:=ResidueField V))
    simp only [map_ofNat,map_mul,map_pow,map_zero] at hp ⊢
    linear_combination (C x)^12*(X-1)*hp
  rw [hl,taylor_mul,taylor_C,taylor_mul,taylor_pow,map_sub,taylor_X,taylor_one,
    map_one,add_sub_cancel_right,map_add,taylor_pow,taylor_X,map_one]
  have h4 : taylor 1 (4:(ResidueField V)[X])=4 := by
    rw [show (4:(ResidueField V)[X])=C 4 by rw [map_ofNat],taylor_C]
  rw [h4]

lemma Single.read_cubic (s : Single z j I w x L) (h : LastTest z H j I Z Q w)
    (hj : j≠0) : ((z.Q.map π)^2).coeff 3=x^13 := by
  have hH := (mul_eq_zero.mp h.separate).resolve_right hj
  subst H
  have h5 : ((z.Q.map π)^2).coeff 5=0 := by
    apply mul_left_cancel₀ (two_unit13 (F:=ResidueField V))
    linear_combination h.right.right_balance
  rw [← s.rightThird,Chart.rhoR,h.right.third_sub (by decide) h5,h.right.right_fourth,
    zero_mul,sub_zero]

end MF01.LastGate.ContactLift.Ends.Twins
