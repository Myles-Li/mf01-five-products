import NLA.MF01.CrossLiftImplicit

/-! Two nested choices of a common divisor. At the second level
    either the 13-column survives or the inverse-square column does. -/
open Polynomial IsLocalRing
namespace MF01.LastGate.CrossLift
variable {V : ValuationSubring AlgClosureReal}
local notation "π" => residue V

lemma select_pair {x y : V} (hx : x≠0) (hy : y≠0) (hu : π x=0) (hv : π y=0) :
    ∃ s v w : V, s≠0 ∧ π s=0 ∧ x=s*v ∧ y=s*w ∧ (v=1 ∨ w=1) := by
  rcases (PreValuationRing.iff_dvd_total.mp (inferInstance : PreValuationRing V)).total x y
      with ⟨w,hw⟩|⟨v,he⟩
  · exact ⟨x,1,w,hx,hu,(mul_one x).symm,hw,.inl rfl⟩
  exact ⟨y,v,1,hy,hv,he,(mul_one y).symm,.inr rfl⟩

structure Levels (r : LocalData V 13 13) (D : (ResidueField V)[X])
    (H U K R J : V[X]) (γ s t u η a b : V) : Prop extends Split r D H U K R γ where
  nonzero : D.coeff 0≠0
  sn : s≠0
  ss : π s=0
  first : γ=s*t
  prime : 13=s*u
  firstUnit : t=1 ∨ u=1
  rescale : U=C s*J
  en : η≠0
  es : π η=0
  square : s^2=η*a
  second : 13=η*b
  secondUnit : a=1 ∨ b=1

variable [CharP (ResidueField V) 13]
variable {r : LocalData V 13 13} {D : (ResidueField V)[X]} {H U K R J : V[X]}
  {γ s t u η a b : V}

lemma Split.levels (h : Split r D H U K R γ) (hc : D.coeff 0≠0) :
    ∃ J s t u η a b, Levels r D H U K R J γ s t u η a b := by
  have hn : (13:V)≠0 := by norm_num
  have hp : π 13=0 := by rw [map_ofNat,zero13]
  obtain ⟨s,t,u,hs,hz,ht,hu,h1⟩ := select_pair h.param hn h.small hp
  obtain ⟨J,hJ⟩ := h.implicit_dvd hc hs ⟨t,ht⟩ ⟨u,hu⟩
  obtain ⟨η,a,b,he,hw,ha,hb,h2⟩ :=
    select_pair (pow_ne_zero 2 hs) hn (by rw [map_pow,hz,zero_pow (by decide)]) hp
  exact ⟨J,s,t,u,η,a,b,h,hc,hs,hz,ht,hu,h1,hJ,he,hw,ha,hb,h2⟩

namespace Levels
variable (h : Levels r D H U K R J γ s t u η a b)
include h

omit [CharP (ResidueField V) 13] in
lemma active (ha : π a≠0) : π u=0 ∧ t=1 := by
  have he : a*u=s*b := by
    apply mul_left_cancel₀ h.en
    rw [← mul_assoc,← h.square,mul_left_comm η,← h.second,h.prime,sq,mul_assoc]
  have hh := congrArg π he
  rw [map_mul,map_mul,h.ss,zero_mul] at hh
  have hu := (mul_eq_zero.mp hh).resolve_left ha
  exact ⟨hu,h.firstUnit.resolve_right (fun hz => zero_ne_one (hu.symm.trans (hz ▸ map_one π)))⟩

omit [CharP (ResidueField V) 13] in
lemma inverse (ha : π a≠0) : X^13∣C 2*(D*J.map π)-1 := by
  obtain ⟨hu,ht⟩ := h.active ha
  rw [X_pow_dvd_iff]
  intro i hi
  have he := congrArg π (h.divide h.sn h.first h.prime h.rescale i hi)
  rw [map_add,map_add,map_mul π,map_mul π,map_mul π,map_ofNat,h.ss,zero_mul,add_zero,
    ← coeff_map,Polynomial.map_mul,h.high,← coeff_map,map_C,ht,map_one,map_one,hu,zero_mul,add_zero] at he
  rw [coeff_sub,coeff_C_mul,he,sub_self]

lemma visible : π a/(4*(D.coeff 0)^13)≠0 ∨ π b≠0 := by
  rcases h.secondUnit with ha|hb
  · left
    rw [ha,map_one]
    exact div_ne_zero one_ne_zero (mul_ne_zero
      (by simpa only [show (4:ResidueField V)=2^2 by norm_num] using
        pow_ne_zero 2 (two_unit13 (F:=ResidueField V))) (pow_ne_zero _ h.nonzero))
  exact .inr (by rw [hb,map_one];exact one_ne_zero)

end Levels
end MF01.LastGate.CrossLift
