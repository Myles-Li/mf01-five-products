import NLA.MF01.TripleChart

/-! The scaled upper and lower errors are recovered by exact
coefficient equations. The actual degree-twenty polynomial is
used only through its divisibility by the fourteenth power. -/
open Polynomial IsLocalRing
namespace MF01.LastGate.ContactLift.Ends.Triple
open Zoom
variable {V : ValuationSubring AlgClosureReal} {c : IntegralUnit V 12 14}
variable {f : Frame c} {g : Block f} {r : Roots g}
local notation "π" => residue V

noncomputable def atOne (P : V[X]) (i : ℕ) := (taylor 1 P).coeff i

lemma range_one {P : V[X]} {n : ℕ} (h : ¬(X-1)^n∣P.map π) :
    ∃ i<n, IsUnit (atOne P i) := by
  by_contra hh
  apply h
  apply Local.shift.mpr
  rw [X_pow_dvd_iff]
  intro i hi
  have hn : ¬IsUnit (atOne P i) := fun he => hh ⟨i,hi,he⟩
  have hz := not_ne_iff.mp (mt (residue_ne_zero_iff_isUnit _).mp hn)
  rwa [atOne,← coeff_map,map_taylor,map_one] at hz

namespace Chart
variable (z : Chart r)

noncomputable def gap := pack 10 (z.P^2).coeff
noncomputable def step := z.Q^2-z.P

lemma read_P (i : ℕ) (hi : i<14) :
    f.d*atOne r.T i=(z.P^2).coeff i*z.t^(20-i) := by
  have hq := X_pow_dvd_iff.mp (Local.shift.mp g.high) i hi
  have hr := congrArg (taylor (1:V)) r.sqR
  rw [map_sub,taylor_pow,taylor_mul,taylor_C] at hr
  have h := congrArg (fun p : V[X] => p.coeff i) hr
  rw [coeff_sub,hq,sub_zero,coeff_C_mul,z.first.sq_coeff] at h
  exact h.symm

lemma read_gap (i : ℕ) : f.d*atOne r.T i=z.gap.coeff i*z.t^(20-i) := by
  rw [gap,coeff_pack]
  by_cases hi : i<10
  · rw [if_pos hi];exact z.read_P i (by omega)
  rw [if_neg hi,zero_mul,atOne,coeff_eq_zero_of_natDegree_lt (by
    rw [natDegree_taylor];exact r.degT.trans_le (le_of_not_gt hi)),mul_zero]

lemma read_step (i : ℕ) : f.b*atOne r.D i=z.step.coeff i*z.t^(10-i) := by
  have hu := congrArg (taylor (1:V)) r.sqU
  rw [map_sub,taylor_pow,taylor_mul,taylor_C] at hu
  have h := congrArg (fun p : V[X] => p.coeff i) hu
  rw [coeff_sub,coeff_C_mul,z.second.sq_coeff,z.first.coeff] at h
  rw [step,coeff_sub,sub_mul]
  exact h.symm

lemma contact : X^14∣z.P^2-z.gap := by
  rw [X_pow_dvd_iff]
  intro i hi
  rw [coeff_sub,sub_eq_zero]
  apply mul_right_cancel₀ (pow_ne_zero (20-i) z.live)
  rw [← z.read_P i hi,← z.read_gap]

lemma gap_degree : z.gap.natDegree<10 := by
  apply Nat.lt_succ_of_le
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  rw [gap,coeff_pack,if_neg (by omega)]

lemma step_degree : z.step.natDegree<5 := by
  apply Nat.lt_succ_of_le
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  apply mul_right_cancel₀ (pow_ne_zero (10-i) z.live)
  rw [← z.read_step,atOne,coeff_eq_zero_of_natDegree_lt (by
    rw [natDegree_taylor];exact r.degD.trans_le (by omega)),mul_zero,zero_mul]

lemma lower_bound (i : ℕ) (hu : IsUnit (atOne r.D i)) :
    z.t^(10-i)∣f.b := by
  obtain ⟨v,hv⟩ := hu.exists_right_inv
  refine ⟨z.step.coeff i*v,?_⟩
  rw [← mul_assoc,mul_comm _ (z.step.coeff i),← z.read_step,mul_assoc,hv,mul_one]

lemma seven : z.t^7∣f.b := by
  obtain ⟨i,hi,hu⟩ := range_one r.not_four
  exact (pow_dvd_pow _ (by omega : 7≤10-i)).trans (z.lower_bound i hu)

lemma nine (hh : ¬(X-1)^2∣f.J.map π) : z.t^9∣f.b := by
  obtain ⟨i,hi,hu⟩ := range_one (mt (r.lower_order (by decide : 2≤5)).mp hh)
  exact (pow_dvd_pow _ (by omega : 9≤10-i)).trans (z.lower_bound i hu)

variable [CharP (ResidueField V) 13]

lemma gap_live : z.gap≠0 := by
  obtain ⟨i,-,hu⟩ := range_one r.not_six
  intro h
  have h0 := z.read_gap i
  rw [h,coeff_zero,zero_mul] at h0
  exact mul_ne_zero f.hd hu.ne_zero h0

lemma fifteen : z.t^15∣f.d := by
  obtain ⟨i,hi,hu⟩ := range_one r.not_six
  obtain ⟨v,hv⟩ := hu.exists_right_inv
  apply (pow_dvd_pow z.t (by omega : 15≤20-i)).trans
  refine ⟨z.gap.coeff i*v,?_⟩
  rw [← mul_assoc,mul_comm _ (z.gap.coeff i),← z.read_gap,mul_assoc,hv,mul_one]

end Chart
end MF01.LastGate.ContactLift.Ends.Triple
