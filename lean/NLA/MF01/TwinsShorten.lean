import NLA.MF01.TwinsSilent

/-! The two transfer multipliers reduce to linear polynomials in
characteristic thirteen, simultaneously and before choosing a profile. -/
open Polynomial IsLocalRing
namespace MF01.LastGate.ContactLift.Ends.Twins
open Zoom
variable {F : Type*} [Field F] {M N L : F[X]} {a b d : F}


variable [CharP F 13]

lemma shorten_left (h : X^8∣X^4*(X-1)^4*L-(X-1)^16*M) :
    X^8∣(1-X)*X^4*L-M := by
  let _ : Fact (Nat.Prime 13) := ⟨by decide⟩
  have hp : (X-1:F[X])^13=X^13-1 := by rw [sub_pow_char (p:=13),one_pow]
  apply (coprime01.pow (m:=8) (n:=4)).dvd_of_dvd_mul_left
  obtain ⟨D,hD⟩ := h
  refine ⟨(1-X)*D-(X-1)^4*X^5*M,?_⟩
  linear_combination (1-X)*hD-(X-1)^4*M*hp

lemma shorten_right (h : (X-1)^8∣X^4*(X-1)^4*L-X^16*N) :
    (X-1)^8∣X*(X-1)^4*L-N := by
  let _ : Fact (Nat.Prime 13) := ⟨by decide⟩
  have hp : (X-1:F[X])^13=X^13-1 := by rw [sub_pow_char (p:=13),one_pow]
  apply (coprime01.symm.pow (m:=8) (n:=4)).dvd_of_dvd_mul_left
  obtain ⟨D,hD⟩ := h
  refine ⟨X*D+X^4*(X-1)^5*N,?_⟩
  linear_combination X*hD-X^4*N*hp

omit [CharP F 13] in
lemma read_right_short (h : (X-1)^8∣X*(X-1)^4*L-N) (i : ℕ) (hi : i<4) :
    (taylor 1 N).coeff (4+i)=((X+1)*taylor 1 L).coeff i := by
  have he := Local.shift.mp h
  rw [map_sub,taylor_mul,taylor_mul,taylor_pow,map_sub,taylor_X,taylor_one,map_one,
    add_sub_cancel_right,mul_comm (X+1),mul_assoc] at he
  rw [← coeff_dvd_sub he (by omega : 4+i<8),Nat.add_comm 4 i,coeff_X_pow_mul]

omit [CharP F 13] in
lemma read_left_short (h : X^8∣(1-X)*X^4*L-M) (i : ℕ) (hi : i<4) :
    M.coeff (4+i)=((1-X)*L).coeff i := by
  rw [mul_comm (1-X),mul_assoc] at h
  rw [← coeff_dvd_sub h (by omega : 4+i<8),Nat.add_comm 4 i,coeff_X_pow_mul]

end MF01.LastGate.ContactLift.Ends.Twins
