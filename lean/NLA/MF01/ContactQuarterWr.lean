import NLA.MF01.ContactOrders

/-! With the higher gap negligible, the lower derivative relation
survives after removing the factor S. -/
open Polynomial IsLocalRing
namespace MF01.LastGate.ContactLift.Quarter
variable {K : Type*} [Field K] {V : ValuationSubring K}
local notation "π" => residue V

lemma lower_wr [CharP (ResidueField V) 13] {B S A J f : V[X]} {n : ℕ} {d : V}
    (hd : d≠0) (hf : f.Monic) (hj : B^2-S=C d*J) (hz : A.map π=0)
    (h : f^(n+1)∣S^2-C d*A) :
    (f.map π)^n ∣ S.map π*wr (B.map π) (J.map π) := by
  have he : C d*(2*S*wr B J+(4*derivative B*A-B*derivative A))=
      B*derivative (S^2-C d*A)-4*derivative B*(S^2-C d*A) := by
    rw [wr,derivative_sub,derivative_C_mul,sq,derivative_mul]
    have hh := congrArg derivative hj
    rw [derivative_sub,derivative_C_mul,sq,derivative_mul] at hh
    linear_combination B*2*S*hh-4*S*derivative B*hj
  have hh : f^n∣2*S*wr B J+(4*derivative B*A-B*derivative A) := by
    apply cancel_scalar hd (hf.pow n)
    rw [he]
    exact dvd_sub (dvd_mul_of_dvd_right (diff_dvd h) _)
      (dvd_mul_of_dvd_right ((pow_dvd_pow f (Nat.le_succ n)).trans h) _)
  have hm := Polynomial.map_dvd π hh
  simp only [Polynomial.map_pow,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_ofNat,
    Polynomial.map_sub,map_wr,← derivative_map,hz,mul_zero,derivative_zero,sub_zero,add_zero] at hm
  apply cancel_scalar two_unit13 ((hf.map π).pow n)
  rwa [map_ofNat,← mul_assoc]

variable {F : Type*} [Field F] [CharP F 13] {B W J : F[X]} {s : ℕ} {t : F}

lemma lift_order (hw : W.eval t≠0) (hs : 3≤s) (hs' : s≤4)
    (he : B=(X-C t)^s*W)
    (h : (X-C t)^(2*s+5)∣B^2*wr B J) : (X-C t)^(6-s)∣J := by
  have hc : IsCoprime (X-C t) W := (irreducible_X_sub_C t).coprime_iff_not_dvd.mpr
    (by rwa [dvd_iff_isRoot,IsRoot])
  rw [he,pow_add,mul_pow,← pow_mul,mul_comm s 2,mul_assoc] at h
  have hd := (mul_dvd_mul_iff_left (pow_ne_zero (2*s) (monic_X_sub_C t).ne_zero)).mp h
  have hv := hc.pow.dvd_of_dvd_mul_left hd
  apply ascend hw hv (i:=0) (by simp) (by omega) (by omega)
  intro k _ hk
  rw [← sub_ne_zero,show 2*(s:F)-(k:F)=((2*s-k:ℕ):F) by
    rw [Nat.cast_sub (by omega),Nat.cast_mul,Nat.cast_ofNat]]
  intro h0
  have hm := Nat.le_of_dvd (by omega : 0<2*s-k) ((CharP.cast_eq_zero_iff F 13 _).mp h0)
  omega

end MF01.LastGate.ContactLift.Quarter
