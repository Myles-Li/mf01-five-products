import NLA.MF01.TwinsRescale

/-! The cubic remainder under each upper error has weight at least
three. Its leading coefficient can be computed after reduction. -/
open Polynomial IsLocalRing
namespace MF01.LastGate.ContactLift.Ends.Twins
open Zoom


noncomputable def short {R : Type*} [CommRing R] (P : R[X]) :=
  pack 8 (P^2).coeff

noncomputable def rho {R : Type*} [CommRing R] (P U : R[X]) :=
  (short P%ₘU).coeff 3

variable {V : ValuationSubring AlgClosureReal}
local notation "π" => residue V
variable {t : V} {T P U W : V[X]} {k : ℕ}

lemma Compare.shrink (h : Compare t 16 6 k (P^2) T) (hk : 8≤k) (hd : T.natDegree<8) :
    T.comp (C t*X)=C (t^6)*short P := by
  ext i
  rw [comp_C_mul_X_coeff,coeff_C_mul,short,coeff_pack]
  by_cases hi : i<8
  · rw [if_pos hi]
    by_cases hh : i≤6
    · rw [h.early i hh,mul_assoc,← pow_add,Nat.sub_add_cancel hh,mul_comm]
    rw [h.late i (by omega) (by omega),← mul_assoc,← pow_add,Nat.add_sub_of_le (by omega),mul_comm]
  rw [if_neg hi,coeff_eq_zero_of_natDegree_lt (hd.trans_le (by omega)),zero_mul,mul_zero]

lemma short_map (P : V[X]) : (short P).map π=short (P.map π) := by
  ext i
  rw [coeff_map,short,short,coeff_pack,coeff_pack,← Polynomial.map_pow,coeff_map]
  split <;> simp

noncomputable def thirdLift (t : V) (P W : V[X]) :=
  pack 4 (fun i => t^(3-i)*(short P%ₘW).coeff i)

lemma Compare.actual (h : Compare t 16 6 k (P^2) T) (hk : 8≤k) (hd : T.natDegree<8)
    (hu : U.Monic) (hn : U.natDegree=4) (hw : Fits t 4 U W) :
    T%ₘU=C (t^3)*thirdLift t P W := by
  ext i
  rw [coeff_C_mul,thirdLift,coeff_pack]
  by_cases hi : i<4
  · rw [if_pos hi,stretch_read h.live hu hn hw (h.shrink hk hd) i (by omega),
      ← mul_assoc,← pow_add,show 6-i=3+(3-i) by omega]
  have h1 : U≠1 := by intro he;rw [he,natDegree_one] at hn;omega
  have he := natDegree_modByMonic_lt T hu h1
  rw [if_neg hi,coeff_eq_zero_of_natDegree_lt (by omega),mul_zero]

lemma third_map (ht : π t=0) (hw : Fits t 4 U W) (P : V[X]) :
    (thirdLift t P W).map π=C (rho (P.map π) (W.map π))*X^3 := by
  ext i
  rw [coeff_map,thirdLift,coeff_pack,coeff_C_mul_X_pow]
  by_cases hi : i<4
  · rw [if_pos hi,map_mul,map_pow,ht]
    by_cases he : i=3
    · rw [if_pos he,he,Nat.sub_self,pow_zero,one_mul,← coeff_map,
        map_modByMonic π (stretch_monic hw).1,short_map,rho]
    rw [if_neg he,zero_pow (by omega : 3-i≠0),zero_mul]
  rw [if_neg hi,map_zero,if_neg (by omega)]

end MF01.LastGate.ContactLift.Ends.Twins
