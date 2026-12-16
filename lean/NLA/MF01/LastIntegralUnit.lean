import NLA.MF01.LastCore13

/-! Normalize distinct endpoints before passing to the residue field.
This retains an integral output and the nonzero difference of values. -/
open Polynomial IsLocalRing
namespace MF01.LastGate

structure IntegralUnit (R : Type*) [CommRing R] (a b : ℕ) where
  θ : R
  P : R[X]
  S : R[X]
  B : R[X]
  L : R[X]
  E : R[X]
  ne : θ≠0
  prog : PrimitiveRows P S B L E
  left : X^a∣P
  right : (X-1)^b∣P-C θ

variable {K : Type*} [Field K] {a b : ℕ} {V : ValuationSubring K}
local notation "π" => residue V
local notation "ι" => V.subtype

lemma dil_comp_unit {k d : K} (hd : d*k=1) {P : K[X]} {n : ℕ}
    (hp : P.natDegree≤n) : dil k n P=C (k^n)*P.comp (C d*X) := by
  ext i
  rw [dil_coeff _ hp,coeff_C_mul,comp_C_mul_X_coeff]
  by_cases hi : i≤n
  · have he : k^n*d^i=k^(n-i) := by
      calc
        _ = k^(n-i)*(d*k)^i := by rw [mul_pow,← mul_assoc,mul_right_comm,← pow_add,
          Nat.sub_add_cancel hi]
        _ = _ := by rw [hd,one_pow,mul_one]
    rw [mul_left_comm,he]
  rw [coeff_eq_zero_of_natDegree_lt (hp.trans_lt (lt_of_not_ge hi))]
  simp

theorem LocalData.integralUnit [CharP (ResidueField V) 13] (c : LocalData V a b)
    (hz : π c.z≠0) : ∃ u : IntegralUnit V a b,
      π u.θ=2*π c.t*((2*π c.z)⁻¹)^32 := by
  have h2 := unit_two V (by decide : 2<13)
  obtain ⟨k,hk⟩ := (h2.mul ((residue_ne_zero_iff_isUnit c.z).mp hz)).exists_right_inv
  let d := 2*c.z
  let A := C d*X-C c.z
  let P := C (k^32)*(c.P.comp A+C c.t)
  let t := 2*c.t*k^32
  have hn : k≠0 := right_ne_zero_of_mul_eq_one hk
  have ht : t≠0 := mul_ne_zero (mul_ne_zero h2.ne_zero c.ht) (pow_ne_zero 32 hn)
  have hl : X^a∣P := by
    obtain ⟨Q,hQ⟩ := c.left
    have hh := congrArg (fun p : V[X] => p.comp A) hQ
    simp only [add_comp,mul_comp,pow_comp,X_comp,C_comp,
      show A+C c.z=C d*X from sub_add_cancel _ _,mul_pow] at hh
    unfold P
    rw [hh]
    exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _
  have hr : (X-1)^b∣P-C t := by
    obtain ⟨Q,hQ⟩ := c.right
    have hh := congrArg (fun p : V[X] => p.comp A) hQ
    have he : A-C c.z=C d*(X-1) := by unfold A d;rw [map_mul,map_ofNat];ring
    simp only [sub_comp,mul_comp,pow_comp,X_comp,C_comp,he,mul_pow] at hh
    rw [show P-C t=C (k^32)*(c.P.comp A-C c.t) by
      unfold P t;rw [map_mul,map_mul,map_ofNat];ring,hh]
    exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _
  have hd : ι d*ι k=1 := by rw [← map_mul,hk,map_one]
  have hU := (((c.prog.map ι).full.translate (-(ι c.z))).shift (ι c.t))
  have hP := hU.dilate (right_ne_zero_of_mul_eq_one hd)
  have he : dil (ι k) 32 (taylor (-(ι c.z)) (c.P.map ι)+C (ι c.t))=P.map ι := by
    rw [dil_comp_unit hd hU.degP,taylor_apply,add_comp,comp_assoc,add_comp,
      X_comp,C_comp,C_comp,map_neg,← sub_eq_add_neg]
    simp only [P,A,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_sub,
      Polynomial.map_add,Polynomial.map_C,Polynomial.map_comp,Polynomial.map_X,map_pow]
  rw [he] at hP
  obtain ⟨s,b',l,e,h,-⟩ := FullRows.integral V hP h2
  refine ⟨⟨t,P,s,b',l,e,ht,h,hl,hr⟩,?_⟩
  have hv := congrArg π hk
  rw [map_mul,map_mul,map_ofNat,map_one] at hv
  change π t=_
  rw [show t=2*c.t*k^32 from rfl,map_mul,map_mul,map_ofNat,map_pow,
    inv_eq_of_mul_eq_one_right hv]

noncomputable def IntegralUnit.reduce (u : IntegralUnit V a b) :
    AtUnit (ResidueField V) a b where
  θ := π u.θ
  P := u.P.map π
  S := u.S.map π
  B := u.B.map π
  L := u.L.map π
  E := u.E.map π
  prog := (u.prog.map π).full
  left := by simpa using Polynomial.map_dvd π u.left
  right := by simpa using Polynomial.map_dvd π u.right

end MF01.LastGate
