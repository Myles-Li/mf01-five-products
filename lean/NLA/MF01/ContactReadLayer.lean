import NLA.MF01.ContactRecover
import NLA.MF01.ContactJoined
import NLA.MF01.ContactPairProduct

/-! Take the second congruence modulo the product of both local
root polynomials. This retains the overlap term in the correction. -/
open Polynomial IsLocalRing
namespace MF01.LastGate.ContactLift.Pair
open Local
variable {V : ValuationSubring AlgClosureReal} [CharP (ResidueField V) 13]
local notation "π" => residue V
variable {c : IntegralUnit V 12 14} {t : ResidueField V} {J W H A : V[X]}
variable {a w b v d p q δ u f g h s : V}

lemma regular_product (ha : π a=0) (hb : π b=0)
    (ht : t^2-2*t+7=0) (hs : c.reduce.S=X^7*(X-1)^8*(X-C (t+1)))
    (hd : δ≠0) (he : (rx a w*ry b v)^2∣c.S^2-C δ*A) :
    X^7*(X-1)^8∣A.map π := by
  have hm := (monic_rx a w).mul (monic_ry b v)
  have hi : (rx a w*ry b v).map π=X^7*(X-1)^8 := by
    rw [Polynomial.map_mul,rx0 ha,ry0 hb]
  have hn := (product_ne hm hi (by decide)).2
  obtain ⟨h1,h0⟩ := quadratic_units ht
  have hc : IsCoprime X (X-C (t+1)) := irreducible_X.coprime_iff_not_dvd.mpr (by
    rw [X_dvd_iff,coeff_zero_eq_eval_zero,eval_sub,eval_X,eval_C,zero_sub,neg_eq_zero]
    rwa [add_comm])
  have hu : Irreducible (X-1:(ResidueField V)[X]) := by
    simpa using irreducible_X_sub_C (1:ResidueField V)
  have hc' : IsCoprime (X-1) (X-C (t+1)) := hu.coprime_iff_not_dvd.mpr (by
    rw [← map_one C,dvd_iff_isRoot,IsRoot,eval_sub,eval_X,eval_C]
    simpa using h1)
  rw [← hi]
  exact regular (D:=X-C (t+1)) hd hm hn he (by rw [hi];exact hs)
    (by rw [hi];exact hc.pow_left.mul_left hc'.pow_left)

theorem read_layer (hc : Joined c a w b v t W H)
    (ht : t^2-2*t+7=0) (hS : c.reduce.S=X^7*(X-1)^8*(X-C (t+1)))
    (ha : Small a w d) (hb : Small b v d)
    (hd : d≠0) (hd0 : π d=0)
    (hp : Z7 a (a^2*w)=d*p) (hq : Z8 b (b^2*v)=d*q)
    (hd' : δ≠0) (ht' : c.θ=δ*u)
    (hf : F7 a (a^2*w)=δ*f) (hg : G7 a (a^2*w)=δ*g)
    (hh : F8 b (b^2*v)=δ*h) (hs : d*p+d*q=δ*s)
    (he : c.S^2-c.P-C d*correction a b v d p q W=C δ*A)
    (hn : π u≠0 ∨ π f≠0 ∨ π g≠0 ∨ π h≠0 ∨ π s≠0 ∨ A.map π≠0) :
    A.map π≠0 ∧ X^5∣A.map π ∧ (X-1)^7∣A.map π+C (π u)-C (π s)*base t := by
  obtain ⟨J,hJ,hJ0⟩ := layer hd hd0 ha hb hp hq hf hg hh hs
  have hm : (rx a w*ry b v)^2∣c.S^2-C δ*(A+C u*H-J*W) := by
    refine ⟨W,?_⟩
    rw [hc.equation,ht',map_mul,correction] at he
    rw [hJ]
    simp only [map_neg,map_add,map_mul] at he ⊢
    linear_combination he
  have h1 := regular_product ha.small hb.small ht hS hd' hm
  rw [Polynomial.map_sub,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_C,
    Polynomial.map_mul,hJ0,hc.image] at h1
  have hl := (dvd_mul_right _ _).trans h1
  have hr := (dvd_mul_left _ _).trans h1
  apply recover ht hn
  · convert dvd_sub hl (dvd_mul_of_dvd_right hc.left (C (π u))) using 1
    rw [signal]
    ring
  convert dvd_sub hr (dvd_mul_of_dvd_right hc.right (C (π u))) using 1
  rw [signal]
  ring

end MF01.LastGate.ContactLift.Pair
