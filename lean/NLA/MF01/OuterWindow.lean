import NLA.MF01.ContactQuarterLayer
import NLA.MF01.SigmaIdeal7
import NLA.MF01.OuterSystem

/-! Retain the coefficient of a² itself, killing a² times the maximal
ideal. The base valuation need not be discrete. -/
open Polynomial IsLocalRing
namespace MF01.LastGate.ContactLift.Outer
open Whole7.SigmaJet
variable {V : ValuationSubring AlgClosureReal} [CharP (ResidueField V) 13]
variable {a w r u : V} {c : IntegralUnit V 12 14} {A N : V[X]}
local notation "π" => residue V

structure Window {R : Type*} [CommRing R] (φ : V →+* R) (a w : V) : Prop where
  second : (φ a)^2≠0
  cut : ∀ x, π x=0 → (φ a)^2*φ x=0
  third : (φ a)^3=0
  mixed : φ a*φ w=0
  square : (φ w)^2=0

theorem window (h : Quarter.Layer c a w r u A N) :
    let I := below (a^2)
    let φ := Ideal.Quotient.mk I
    Window φ a w ∧ Nontrivial (V ⧸ I) ∧ CharP (V ⧸ I) 13 := by
  let I := below (a^2)
  let φ := Ideal.Quotient.mk I
  have h2 : (φ a)^2≠0 := by
    intro he
    have hi : a^2*1∈I := by
      rw [mul_one,← Ideal.Quotient.eq_zero_iff_mem,map_pow]
      exact he
    exact one_ne_zero ((map_one π).symm.trans (visible (pow_ne_zero 2 h.live) hi))
  have hcut (x : V) (hx : π x=0) : (φ a)^2*φ x=0 := by
    rw [← map_pow,← map_mul,Ideal.Quotient.eq_zero_iff_mem]
    exact below_mul hx
  have h3 : (φ a)^3=0 := by rw [pow_succ];exact hcut a h.small
  refine ⟨⟨h2,hcut,h3,?_,?_⟩,⟨_,_,h2⟩,⟨?_⟩⟩
  · obtain ⟨m,hm,hm0⟩ := h.later
    rw [hm,map_mul,← mul_assoc,← sq]
    exact hcut m hm0
  · obtain ⟨v,hv,-⟩ := h.depth
    rw [← map_pow,hv,map_mul,map_pow,h3,zero_mul]
  intro n
  constructor
  · intro hn
    have hi : (n:V)∈I := Ideal.Quotient.eq_zero_iff_mem.mp ((map_natCast φ n).trans hn)
    obtain ⟨v,hv,he⟩ := below_iff.mp hi
    apply (CharP.cast_eq_zero_iff (ResidueField V) 13 n).mp
    rw [← map_natCast π,← he,map_mul,hv,mul_zero]
  rintro ⟨m,rfl⟩
  have hp : (13 : V ⧸ I)=0 := by
    rw [← map_ofNat φ 13,h.ram,map_mul,map_pow,h3,zero_mul]
  rw [Nat.cast_mul,Nat.cast_ofNat,hp,zero_mul]

variable {R : Type*} [CommRing R] {φ : V →+* R}

omit [CharP (ResidueField V) 13] in
lemma Window.locus (h : Window φ a w) {z : V} (hz : locusValue (π z)=0) :
    (φ a)^2*locusValue (φ z)=0 := by
  have hs : π (locusValue z)=0 := by
    simpa only [locusValue,map_mul,map_sub,map_one,map_pow,map_ofNat,map_add] using hz
  simpa only [locusValue,map_mul,map_sub,map_one,map_pow,map_ofNat,map_add] using
    h.cut (locusValue z) hs

end MF01.LastGate.ContactLift.Outer
