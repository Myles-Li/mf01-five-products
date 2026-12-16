import NLA.MF01.CrossLiftLocked

/-! The two-level quotient V/(13) retains a nonzero square-zero element.
    Unit tests still reduce to the residue field of V. -/
open Polynomial IsLocalRing
namespace MF01.LastGate.CrossLift

abbrev Thick (V : ValuationSubring AlgClosureReal) :=
  (↥V) ⧸ Ideal.span {(13:V)}

namespace Thick
variable (V : ValuationSubring AlgClosureReal) [CharP (ResidueField V) 13]

noncomputable def red : V →+* Thick V := Ideal.Quotient.mk (Ideal.span {13})

noncomputable def bar : Thick V →+* ResidueField V :=
  Ideal.Quotient.lift _ (residue V) (by
    intro a ha
    obtain ⟨q,hq⟩ := Ideal.mem_span_singleton.mp ha
    rw [hq,map_mul,map_ofNat,zero13,zero_mul])

@[simp] lemma bar_red (x : V) : bar V (red V x)=residue V x := rfl

lemma nontrivial : Nontrivial (Thick V) :=
  ⟨0,1,fun h => zero_ne_one ((map_zero (bar V)).symm.trans
    ((congrArg (bar V) h).trans (map_one (bar V))))⟩

omit [CharP (ResidueField V) 13] in
lemma prime : (13:Thick V)=0 := by
  rw [← map_ofNat (red V) 13]
  exact (Ideal.Quotient.eq_zero_iff_dvd _ _).mpr (dvd_refl _)

lemma char : CharP (Thick V) 13 := by
  constructor
  intro n
  constructor
  · intro h
    apply (CharP.cast_eq_zero_iff (ResidueField V) 13 n).mp
    rw [← map_natCast (bar V),h,map_zero]
  rintro ⟨q,rfl⟩
  rw [Nat.cast_mul,Nat.cast_ofNat,prime,zero_mul]

lemma unit (x : Thick V) : IsUnit x ↔ bar V x≠0 := by
  constructor
  · intro h
    exact (h.map (bar V)).ne_zero
  obtain ⟨a,rfl⟩ := (show Function.Surjective (red V) from Ideal.Quotient.mk_surjective) x
  intro h
  exact ((residue_ne_zero_iff_isUnit a).mp h).map (red V)

end Thick

variable {V : ValuationSubring AlgClosureReal} {γ f : V}

lemma square_nil (hn : γ≠0) (hs : residue V γ=0) (hu : IsUnit f) (he : 13=γ^2*f) :
    Thick.red V γ≠0 ∧ Thick.red V γ^2=0 := by
  constructor
  · intro hz
    obtain ⟨q,hq⟩ := (Ideal.Quotient.eq_zero_iff_dvd (13:V) γ).mp hz
    rw [he,sq,mul_assoc,mul_assoc] at hq
    have hh : 1=γ*(f*q) := mul_left_cancel₀ hn (by rw [mul_one];exact hq)
    have he' := congrArg (residue V) hh
    rw [map_mul,map_mul,map_one,hs,zero_mul] at he'
    exact one_ne_zero he'
  rw [← map_pow]
  apply (Ideal.Quotient.eq_zero_iff_dvd _ _).mpr
  rw [he]
  simpa only [mul_one] using mul_dvd_mul_left (γ^2) (hu.dvd : f∣1)

end MF01.LastGate.CrossLift
