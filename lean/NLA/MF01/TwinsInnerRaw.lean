import NLA.MF01.TwinsInnerNinth

/-! Integer coefficient formulas common to all three quadratic inputs. -/
open Polynomial IsLocalRing
namespace MF01.LastGate.ContactLift.Ends.Twins
open Zoom
variable {F : Type*} [Field F] {P U D : F[X]} {x y b H : F}

lemma ShortTwo.raw (h : ShortTwo P U x y) :
    P.coeff 0=7*x^6*y+105*x^4*y^2+210*x^2*y^3+35*y^4 ∧
    P.coeff 1=1*x^7+42*x^5*y+210*x^3*y^2+140*x*y^3 ∧
    P.coeff 2=7*x^6+105*x^4*y+210*x^2*y^2+35*y^3 ∧
    P.coeff 3=21*x^5+140*x^3*y+105*x*y^2 ∧
    P.coeff 4=35*x^4+105*x^2*y+21*y^2 ∧
    P.coeff 5=35*x^3+42*x*y ∧
    P.coeff 6=21*x^2+7*y ∧
    P.coeff 7=7*x ∧
    U.coeff 0=210*x^4+360*x^2*y+45*y^2 ∧
    U.coeff 1=120*x^3+90*x*y ∧
    U.coeff 2=45*x^2+10*y ∧
    U.coeff 3=10*x := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals
    first | rw [h.p _ (by decide),two,quad_coeff] | rw [h.u _ (by decide),two,quad_coeff]
    norm_num [Finset.sum_range_succ,Nat.choose]
    ring

lemma low_two_entry (P U : F[X]) :
    (U^2-P).coeff 2=2*U.coeff 0*U.coeff 2+(U.coeff 1)^2-P.coeff 2 := by
  rw [coeff_sub,sq U,conv_n];norm_num [Finset.sum_range_succ];ring

end MF01.LastGate.ContactLift.Ends.Twins
