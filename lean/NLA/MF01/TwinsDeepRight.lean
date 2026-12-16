import NLA.MF01.TwinsRightQuadratic

/-! At the deeper quotient scale the right error has a sixth-order
zero in the residue field, including when the top coefficient is zero. -/
open Polynomial IsLocalRing
namespace MF01.LastGate.ContactLift.Ends.Twins
open Zoom
variable {V : ValuationSubring AlgClosureReal}
local notation "π" => residue V


variable {t : V} {P T M : V[X]}

lemma Compare.sixth_support [CharP (ResidueField V) 13] (h : Compare t 16 6 14 (P^2) T)
    (hd : P.natDegree≤8) (ht : P.coeff 8=1) (hn : T.natDegree<8)
    (he : T=C (t^2)*M) (h4 : ((P.map π)^2).coeff 4=0) :
    X^6∣M.map π := by
  apply X_pow_dvd_iff.mpr
  intro i hi
  rw [coeff_map]
  by_cases ha : i=5
  · rw [ha]
    have hu : IsUnit (11:V) := by
      apply (residue_ne_zero_iff_isUnit _).mp
      rw [map_ofNat]
      exact_mod_cast (show ((11:ℕ):ResidueField V)≠0 from fun hz => (by decide : ¬13∣11)
        ((CharP.cast_eq_zero_iff _ 13 11).mp hz))
    exact h.transfer_five hd ht hn hu he
  have hh := h.early i (by omega)
  rw [he,coeff_C_mul,show 6-i=2+(4-i) by omega,pow_add,mul_left_comm ((P^2).coeff i)] at hh
  have hr := mul_left_cancel₀ (pow_ne_zero 2 h.live) hh
  rw [hr,map_mul,map_pow,h.small]
  by_cases hm : i=4
  · rw [hm,← coeff_map,Polynomial.map_pow,h4,zero_mul]
  rw [zero_pow (by omega : 4-i≠0),mul_zero]

variable {c : IntegralUnit V 12 14} {f : Frame c} {g : Blocks f} {r : Roots g}
variable {z : Chart r} {α : V}

lemma Chart.deep_right [CharP (ResidueField V) 13] (ha : z.a=z.t^2*α)
    (h4 : ((z.Q.map π)^2).coeff 4=0) :
    (X-1)^6∣C (π α)*r.upper.D.map π := by
  have hn : (taylor 1 (C z.a*r.upper.D)).natDegree<8 := by
    rw [natDegree_taylor];exact (natDegree_C_mul_le _ _).trans_lt r.upper.degD
  have he : taylor 1 (C z.a*r.upper.D)=C (z.t^2)*taylor 1 (C α*r.upper.D) := by
    rw [ha,map_mul C,mul_assoc,taylor_mul,taylor_C]
  have h := z.highR.sixth_support z.fitQ.degree z.fitQ.top hn he h4
  rw [map_taylor,map_one,Polynomial.map_mul,Polynomial.map_C] at h
  exact Local.shift.mpr h

end MF01.LastGate.ContactLift.Ends.Twins
