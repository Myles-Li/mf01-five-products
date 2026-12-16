import NLA.MF01.ContactQuarterFront

/-! Extra differential contact when the two square errors are
integral at the same scale. -/
open Polynomial IsLocalRing
namespace MF01.LastGate.ContactLift.Ends
variable {R : Type*} [CommRing R] {f S B A J : R[X]} {n i : ℕ}

noncomputable def wr4 (B A : R[X]) := 4*derivative B*A-B*derivative A

lemma fourth_diff [IsDomain R] {d : R} (hd : d≠0) (hf : f.Monic)
    (hj : B^2-S=C d*J) (h : f^(n+1)∣S^2-C d*A) :
    f^n∣2*S*wr B J+wr4 B A := by
  apply cancel_scalar hd (hf.pow n)
  have he : C d*(2*S*wr B J+wr4 B A)=
      B*derivative (S^2-C d*A)-4*derivative B*(S^2-C d*A) := by
    rw [wr,wr4,derivative_sub,derivative_C_mul,sq,derivative_mul]
    have hh := congrArg derivative hj
    rw [derivative_sub,derivative_C_mul,sq,derivative_mul] at hh
    linear_combination B*2*S*hh-4*S*derivative B*hj
  rw [he]
  exact dvd_sub (dvd_mul_of_dvd_right (diff_dvd h) _)
    (dvd_mul_of_dvd_right ((pow_dvd_pow f (Nat.le_succ n)).trans h) _)

lemma boost {k : ℕ} (hk : n≤2*(k+1)+k) (hb : f^(k+1)∣B) (hs : S=B^2)
    (hh : f^n∣2*S*wr B J+wr4 B A) : f^(n+(k+1))∣wr S A := by
  have hw : f^k∣wr B J := dvd_sub
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (diff_dvd hb) _) _)
    (dvd_mul_of_dvd_left ((pow_dvd_pow f (Nat.le_succ _)).trans hb) _)
  have hh' : f^n∣S*wr B J := by
    apply (pow_dvd_pow f hk).trans
    rw [pow_add,mul_comm 2,pow_mul,hs]
    exact mul_dvd_mul (pow_dvd_pow_of_dvd hb 2) hw
  have hd : f^n∣wr4 B A := (dvd_add_right (by
    rw [mul_assoc];exact dvd_mul_of_dvd_right hh' 2)).mp hh
  rw [pow_add,hs,show wr (B^2) A=wr4 B A*B by
    rw [wr,wr4,sq,derivative_mul];ring]
  exact mul_dvd_mul hd hb

variable {K : Type*} [Field K] {V : ValuationSubring K}
local notation "π" => residue V

theorem extra {k : ℕ} {f S B A J : V[X]} {d : V}
    (hd : d≠0) (hf : f.Monic) (hj : B^2-S=C d*J) (h : f^(n+1)∣S^2-C d*A)
    (hk : n≤2*(k+1)+k) (hb : (f.map π)^(k+1)∣B.map π) (hs : S.map π=(B.map π)^2) :
    (f.map π)^(n+(k+1))∣wr (S.map π) (A.map π) := by
  have hh := Polynomial.map_dvd π (fourth_diff hd hf hj h)
  simp only [wr4,Polynomial.map_pow,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_ofNat,
    Polynomial.map_sub,map_wr,← derivative_map] at hh
  exact boost hk hb hs hh

end MF01.LastGate.ContactLift.Ends
