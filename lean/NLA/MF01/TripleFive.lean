import NLA.MF01.TripleLayer

/-! A simultaneous reading of the first five Taylor coefficients.
Smallness is imposed on the scaled coefficients, never by
discarding powers of an element before dividing. -/
open Polynomial IsLocalRing
namespace MF01.LastGate.ContactLift.Ends.Triple
variable {V : ValuationSubring AlgClosureReal} {c : IntegralUnit V 12 14}
variable {f : Frame c} {g : Block f} {r : Roots g} {z : Chart r}
local notation "π" => residue V

lemma cut_five {P : V[X]} {q : V} {a : ResidueField V}
    (v : ℕ → V) (he : ∀ i, i≤4 → atOne P i=q*v i)
    (hz : ∀ i, i<4 → π (v i)=0) (ha : π (v 4)=a) :
    ∃ M : V[X], (X-1)^5∣P-C q*M ∧ M.map π=C a*(X-1)^4 := by
  refine ⟨taylor (-1) (Zoom.pack 5 v),?_,?_⟩
  · apply Local.shift.mpr
    rw [map_sub,taylor_mul,taylor_C,taylor_taylor,add_neg_cancel,taylor_zero]
    apply X_pow_dvd_iff.mpr
    intro i hi
    rw [coeff_sub,coeff_C_mul,Zoom.coeff_pack,if_pos hi]
    exact sub_eq_zero.mpr (he i (by omega))
  have h : (Zoom.pack 5 v).map π=C a*X^4 := by
    ext i
    rw [coeff_map,Zoom.coeff_pack,coeff_C_mul_X_pow]
    by_cases ht : i=4
    · rw [ht,if_pos (by decide : 4<5),if_pos rfl,ha]
    by_cases hi : i<5
    · rw [if_pos hi,if_neg ht,hz _ (by omega)]
    rw [if_neg hi,if_neg ht,map_zero]
  rw [map_taylor,h,taylor_mul,taylor_C,taylor_pow,taylor_X,map_neg,map_one,
    map_neg,map_one,← sub_eq_add_neg]

namespace Layer
variable (h : Layer z)

lemma cutT : ∃ M : V[X], (X-1)^5∣r.T-C h.q*M ∧
    M.map π=C (π (h.W.coeff 4))*(X-1)^4 := by
  apply cut_five (fun i => h.W.coeff i*z.t^(4-i)) h.low
  · intro i hi
    rw [map_mul,map_pow,z.small,zero_pow (by omega : 4-i≠0),mul_zero]
  rw [Nat.sub_self,pow_zero,mul_one]

lemma cutR : ∃ M : V[X], (X-1)^5∣r.R-C h.q*M ∧ M.map π=0 := by
  have hz (i : ℕ) (hi : i≤4) : π (z.P.coeff i*z.t^(9-i)*h.l)=0 := by
    rw [map_mul,map_mul,map_pow,z.small,zero_pow (by omega : 9-i≠0),mul_zero,zero_mul]
  have he (i : ℕ) (hi : i≤4) : atOne r.R i=h.q*(z.P.coeff i*z.t^(9-i)*h.l) := by
    rw [atOne,z.first.coeff,show 10-i=(9-i)+1 by omega,pow_succ,h.ratio]
    ring
  obtain ⟨M,hM,hm⟩ := cut_five _ he (fun i hi => hz i hi.le) (hz 4 le_rfl)
  rw [map_zero,zero_mul] at hm
  exact ⟨M,hM,hm⟩

lemma cutU : ∃ M : V[X], (X-1)^5∣r.U-C h.q*M ∧
    M.map π=C (π (z.Q.coeff 4)*π h.l)*(X-1)^4 := by
  apply cut_five (fun i => z.Q.coeff i*z.t^(4-i)*h.l)
  · intro i hi
    rw [atOne,z.second.coeff,show 5-i=(4-i)+1 by omega,pow_succ,h.ratio]
    ring
  · intro i hi
    rw [map_mul,map_mul,map_pow,z.small,zero_pow (by omega : 4-i≠0),mul_zero,zero_mul]
  rw [Nat.sub_self,pow_zero,mul_one,map_mul]

end Layer
end MF01.LastGate.ContactLift.Ends.Triple
