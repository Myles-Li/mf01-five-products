import NLA.MF01.OuterWindow
import NLA.MF01.ContactQuarter
import NLA.MF01.ContactPairPack

/-! Two monic approximations and the lower normalized error. -/
open Polynomial IsLocalRing
namespace MF01.LastGate.ContactLift.Outer
variable {R : Type*} [CommRing R]

noncomputable def smallRoot (s w : R) :=
  taylor (-1) (Quarter.root s (2*s^2*w))

noncomputable def correction (s w : R) :=
  taylor (-1) (C (-1848+2464*w-672*w^2)*X^3+
    C (s*(8008-13552*w+6048*w^2-448*w^3))*X^2+
    C (s^2*(-42416+81312*w-45248*w^2+6272*w^3))*X+
    C (s^3*(243364-524832*w+358176*w^2-79744*w^3+3136*w^4)))

lemma correct (s w : R) :
    smallRoot s w^2-Pair.ry (2*s) w=C (s^5)*correction s w := by
  rw [smallRoot,Pair.ry,← taylor_pow,← map_sub,
    show (2*s)^2*w=2*(2*s^2*w) by ring,Quarter.square,correction]
  conv_rhs => lhs;rw [← taylor_C (-1)]
  rw [← taylor_mul]
  congr 1
  simp only [Quarter.low,Quarter.first,Quarter.second,map_mul,map_add,map_neg,
    map_sub,map_ofNat,map_pow]
  ring

lemma monoSmall (s w : R) : (smallRoot s w).Monic := by
  rw [smallRoot,Monic,leadingCoeff_taylor]
  exact Quarter.monic _ _

lemma small_zero {K : Type*} [CommRing K] (φ : R →+* K)
    {s : R} (hs : φ s=0) (w : R) : (smallRoot s w).map φ=(X-1)^4 := by
  rw [smallRoot,map_taylor,(Quarter.image φ hs (b:=2*s^2*w) (by simp [hs])).1,
    taylor_pow,taylor_X,map_neg,map_neg,map_one,map_one,← sub_eq_add_neg]

lemma thirteen [CharP R 13] : (13:R)=0 := by exact_mod_cast CharP.cast_eq_zero R 13

lemma disappears {x : R} (hc : x^3=0) (i : ℕ) (hi : 3 ≤ i) : x^i=0 :=
  pow_eq_zero_of_le hi hc

def inverse (w : R) := 6+8*w

lemma inverse_ok [CharP R 13] {z : R} (hz : z^2=0) :
    inverse z*(11+7*z)=1 := by
  unfold inverse
  linear_combination (5+10*z)*(thirteen (R:=R))+56*hz

lemma simple_correct [CharP R 13] {x z : R} (hw : x*z=0) (hz : z^2=0) :
    -1848+2464*z-672*z^2=11+7*z ∧
    x*(8008-13552*z+6048*z^2-448*z^3)=0 ∧
    x^2*(-42416+81312*z-45248*z^2+6272*z^3)=(11+7*z)*(11*(2*x)^2) := by
  have h3 : z^3=0 := pow_eq_zero_of_le (by decide : 2≤3) hz
  rw [h3,hz]
  refine ⟨?_,?_,?_⟩
  · linear_combination (-143+189*z)*(thirteen (R:=R))
  · linear_combination 616*x*(thirteen (R:=R))-13552*hw
  linear_combination -3300*x^2*(thirteen (R:=R))+81004*x*hw

variable {V : ValuationSubring AlgClosureReal} {φ : V →+* R} {a w s : V}
variable (h : Window φ a w)
include h

lemma Window.big : (Pair.ry a w).map φ=r8 (φ a) := by
  have hw : (φ a)^2*φ w=0 := by rw [sq,mul_assoc,h.mixed,mul_zero]
  simp only [Pair.ry,map_taylor,Local.root8,Polynomial.map_add,Polynomial.map_mul,
    Polynomial.map_pow,Polynomial.map_X,Polynomial.map_C,map_mul φ,map_ofNat φ,map_pow φ,
    map_sub φ,map_add φ,map_neg φ,map_one φ,hw,h.third,disappears h.third 4 (by decide),
    disappears h.third 5 (by decide),
    disappears h.third 6 (by decide),
    disappears h.third 7 (by decide),
    disappears h.third 8 (by decide)]
  simp only [map_add,taylor_C,taylor_mul,taylor_pow,taylor_X,map_neg,map_one,
    map_zero,zero_mul,mul_zero,sub_zero,zero_add,add_zero,r8]
  simp only [map_mul,map_neg,map_ofNat,map_pow,map_sub,map_zero]
  ring

variable [CharP R 13]

lemma Window.half (ha : a=2*s) : (φ s)^3=0 ∧ φ s*φ w=0 := by
  have hc := h.third
  have hw := h.mixed
  rw [ha,map_mul,map_ofNat] at hc hw
  constructor
  · linear_combination 5*hc-3*(φ s)^3*(thirteen (R:=R))
  linear_combination 7*hw-(φ s)*(φ w)*(thirteen (R:=R))

lemma Window.little (ha : a=2*s) : (smallRoot s w).map φ=r4 (φ a) := by
  obtain ⟨hc,hw⟩ := h.half ha
  have hz : (φ s)^2*φ w=0 := by rw [sq,mul_assoc,hw,mul_zero]
  have hq : -6*(φ s)^2=5*(2*φ s)^2 := by linear_combination -2*(φ s)^2*(thirteen (R:=R))
  simp only [smallRoot,map_taylor,Quarter.root,Polynomial.map_add,Polynomial.map_mul,
    Polynomial.map_pow,Polynomial.map_X,Polynomial.map_C,map_mul φ,map_ofNat φ,map_pow φ,
    map_sub φ,map_add φ,map_neg φ,map_one φ,ha,mul_assoc (2:R) ((φ s)^2),hz,hc,mul_zero,add_zero,
    disappears hc 4 (by decide),hq]
  simp only [map_add,taylor_C,taylor_mul,taylor_pow,taylor_X,map_neg,map_one,
    map_zero,zero_mul,sub_zero,add_zero,r4]
  simp only [map_mul,map_ofNat,map_pow,map_sub,map_zero]
  ring

lemma Window.corrected (ha : a=2*s) :
    (correction s w).map φ=C (11+7*φ w)*n4 (φ a) := by
  obtain ⟨hc,hw⟩ := h.half ha
  obtain ⟨h1,h2,h3⟩ := simple_correct hw h.square
  simp only [correction,map_taylor,Polynomial.map_add,Polynomial.map_mul,
    Polynomial.map_pow,Polynomial.map_X,Polynomial.map_C,map_mul φ,map_ofNat φ,map_pow φ,
    map_sub φ,map_add φ,map_neg φ,map_one φ,h1,h2,h3,ha,hc]
  simp only [map_add,taylor_C,taylor_mul,taylor_pow,taylor_X,map_neg,map_one,
    map_zero,zero_mul,add_zero,n4]
  simp only [map_mul,map_ofNat,map_pow,map_add]
  ring

end MF01.LastGate.ContactLift.Outer
