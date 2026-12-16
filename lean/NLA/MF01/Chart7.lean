import NLA.MF01.WholeInput7
import NLA.MF01.Stretch7
import NLA.MF01.ThreeShapes7

/-! Assemble the six equations in valuation-ring coordinates and verify
that the translation respects the three residue classes. -/
open Polynomial IsLocalRing
namespace MF01.Whole7
open Hermite7 (Input Shapes)
open Hermite19 (K)
open Terms19 (Point)
variable {V : ValuationSubring K}
local notation "π" => residue V

lemma ring_root (d : V) {n : ℕ} (hn : 0 < n) : ∃ q : V, q^n=d := by
  let f := algebraMap V K
  obtain ⟨x,hx⟩ := IsAlgClosed.exists_pow_nat_eq (f d) hn
  have hi : IsIntegral V x :=
    IsIntegral.of_pow hn (hx.symm ▸ (show IsIntegral V (f d) from isIntegral_algebraMap))
  obtain ⟨q,hq⟩ := (isIntegrallyClosed_iff K).mp (inferInstance : IsIntegrallyClosed V) hi
  refine ⟨q, IsFractionRing.injective V K ?_⟩
  rw [map_pow,hq,hx]

lemma ring_input (y : Input V) (w : V) (hw : 27*w=y.z) :
    Zeros (coords w y.r y.s y.t y.g) := by
  have h := y.rows
  rw [← hw] at h
  have h' := h.map V.subtype
  rw [Polynomial.map_add,Polynomial.map_mul,Polynomial.map_mul,Polynomial.map_mul,
    Polynomial.map_pow,Polynomial.map_pow,Polynomial.map_add,Polynomial.map_X,
    Polynomial.map_C,Polynomial.map_C,Hermite7.H_map,Hermite7.cubic_map,
    map_mul,map_ofNat] at h'
  apply zeros_pull V.subtype Subtype.val_injective
  rw [show send V.subtype (coords w y.r y.s y.t y.g) =
      coords (V.subtype w) (V.subtype y.r) (V.subtype y.s)
        (V.subtype y.t) (V.subtype y.g) by
    simp only [send,coords,map_add,map_mul,map_sub,map_neg,map_pow,map_ofNat]]
  exact vanish_orig _ _ _ _ _ h'

variable [CharP (ResidueField V) 7]

lemma seven_zero : (7:ResidueField V) = 0 := by
  exact_mod_cast CharP.cast_eq_zero (ResidueField V) 7

lemma centered (y : Input V) (hz : π y.z=0) :
    ∃ a b c d : V, Zeros ⟨y.z,a,b,c,d⟩ ∧
    π a=π y.r ∧ π b=π y.s ∧ π c=π y.t ∧ π d=π y.g := by
  have hu : IsUnit (27:V) := by
    rw [← residue_ne_zero_iff_isUnit,map_ofNat]
    exact_mod_cast (show ((27:ℕ):ResidueField V) ≠ 0 from fun h =>
      (by decide : ¬7 ∣ 27) ((CharP.cast_eq_zero_iff _ 7 _).mp h))
  obtain ⟨u,hu⟩ := hu.exists_right_inv
  let w := u*y.z
  have hw : 27*w=y.z := by rw [show w=u*y.z from rfl,← mul_assoc,hu,one_mul]
  have h0 : π w=0 := by simp [w,hz]
  have h := ring_input y w hw
  unfold coords at h
  rw [hw] at h
  have h1 : (-1776060 : ResidueField V) = 1 := by
    linear_combination -253723 * (seven_zero (V:=V))
  refine ⟨_,_,_,_,h,?_⟩
  simp [h0]
  rw [map_ofNat,← neg_mul,h1,one_mul]

end MF01.Whole7
