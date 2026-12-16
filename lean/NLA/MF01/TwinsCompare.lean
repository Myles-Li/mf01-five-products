import NLA.MF01.TwinsChart

/-! Compare the two polynomials at complementary powers of the same
scale. The equations hold in the original valuation ring. -/
open Polynomial IsLocalRing
namespace MF01.LastGate.ContactLift.Ends.Twins

variable {V : ValuationSubring AlgClosureReal}
local notation "π" => residue V

structure Compare (t : V) (N m k : ℕ) (G A : V[X]) : Prop where
  live : t≠0
  small : π t=0
  bounds : m<k ∧ k≤N
  coeff : ∀ i<k, G.coeff i*t^(N-i)=t^(N-m)*A.coeff i

namespace Compare
variable {t : V} {N m k : ℕ} {G A : V[X]} (h : Compare t N m k G A)
include h

lemma early (i : ℕ) (hi : i≤m) : A.coeff i=G.coeff i*t^(m-i) := by
  obtain ⟨h1,h2⟩ := h.bounds
  apply mul_left_cancel₀ (pow_ne_zero (N-m) h.live)
  rw [← h.coeff i (by omega),show N-i=N-m+(m-i) by omega,pow_add]
  ring

lemma late (i : ℕ) (hi : m≤ i) (hk : i<k) : G.coeff i=t^(i-m)*A.coeff i := by
  have h1 := h.bounds.2
  apply mul_right_cancel₀ (pow_ne_zero (N-i) h.live)
  rw [h.coeff i hk,show N-m=i-m+(N-i) by omega,pow_add]
  ring

lemma support : X^m∣A.map π := by
  apply X_pow_dvd_iff.mpr
  intro i hi
  rw [coeff_map,h.early i hi.le,map_mul,map_pow,h.small,zero_pow (by omega : m-i≠0),mul_zero]

lemma middle : (G.map π).coeff m=(A.map π).coeff m := by
  rw [coeff_map,coeff_map,h.early m le_rfl,Nat.sub_self,pow_zero,mul_one]

lemma vanish (i : ℕ) (hi : m < i) (hk : i<k) : (G.map π).coeff i=0 := by
  rw [coeff_map,h.late i hi.le hk,map_mul,map_pow,h.small,zero_pow (by omega : i-m≠0),zero_mul]

lemma zero (i : ℕ) (hi : m≤ i) (hk : i<k) (hd : A.natDegree < i) : G.coeff i=0 := by
  rw [h.late i hi hk,coeff_eq_zero_of_natDegree_lt hd,mul_zero]

end Compare

variable {c : IntegralUnit V 12 14} {f : Frame c} {g : Blocks f} {r : Roots g}
namespace Chart
variable (z : Chart r)

lemma highL : Compare z.t 16 6 12 (z.P^2) (C z.a*r.upper.T) := by
  refine ⟨z.live,z.small,by decide,?_⟩
  intro i hi
  have he := congrArg (fun P : V[X] => P.coeff i) r.upper.sqP
  rw [coeff_sub,X_pow_dvd_iff.mp g.low i hi,sub_zero,z.fitP.sq_coeff,coeff_C_mul] at he
  simp only [z.upper,show 8+8=(16:ℕ) by decide] at he
  rw [he,coeff_C_mul,show 16-6=(10:ℕ) by decide];ring

lemma highR : Compare z.t 16 6 14 (z.Q^2) (taylor 1 (C z.a*r.upper.D)) := by
  refine ⟨z.live,z.small,by decide,?_⟩
  intro i hi
  have hr := congrArg (taylor (1:V)) r.upper.sqQ
  rw [map_sub,taylor_pow,taylor_mul,taylor_C] at hr
  have he := congrArg (fun P : V[X] => P.coeff i) hr
  rw [coeff_sub,X_pow_dvd_iff.mp (Local.shift.mp g.high) i hi,sub_zero,z.fitQ.sq_coeff,
    coeff_C_mul] at he
  rw [taylor_mul,taylor_C,coeff_C_mul]
  simp only [z.upper,show 8+8=(16:ℕ) by decide] at he
  rw [he,show 16-6=(10:ℕ) by decide];ring

lemma lowL : Compare z.t 8 3 8 (z.U^2-z.P) (C z.b*r.lower.T) := by
  refine ⟨z.live,z.small,by decide,?_⟩
  intro i hi
  have he := congrArg (fun P : V[X] => P.coeff i) r.lower.sqP
  rw [coeff_sub,z.fitU.sq_coeff,z.fitP.coeff,coeff_C_mul] at he
  simp only [z.lower,show 4+4=(8:ℕ) by decide] at he
  rw [coeff_sub,sub_mul,he,coeff_C_mul,show 8-3=(5:ℕ) by decide];ring

lemma lowR : Compare z.t 8 3 8 (z.W^2-z.Q) (taylor 1 (C z.b*r.lower.D)) := by
  refine ⟨z.live,z.small,by decide,?_⟩
  intro i hi
  have hr := congrArg (taylor (1:V)) r.lower.sqQ
  rw [map_sub,taylor_pow,taylor_mul,taylor_C] at hr
  have he := congrArg (fun P : V[X] => P.coeff i) hr
  rw [coeff_sub,z.fitW.sq_coeff,z.fitQ.coeff,coeff_C_mul] at he
  simp only [z.lower,show 4+4=(8:ℕ) by decide] at he
  rw [coeff_sub,sub_mul,he,taylor_mul,taylor_C,coeff_C_mul,show 8-3=(5:ℕ) by decide];ring

end Chart
end MF01.LastGate.ContactLift.Ends.Twins
