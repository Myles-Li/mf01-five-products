import NLA.MF01.LastModel26

/-! Move distinct reduced endpoints to zero and one, even if the
reduced values at the two endpoints are equal. -/
open Polynomial IsLocalRing
namespace MF01.LastGate
variable {F : Type*} [Field F] {a b : ℕ} {P S B L E : F[X]}

structure AtUnit (F : Type*) [Field F] (a b : ℕ) where
  θ : F
  P : F[X]
  S : F[X]
  B : F[X]
  L : F[X]
  E : F[X]
  prog : FullRows P S B L E
  left : X^a∣P
  right : (X-1)^b∣P-C θ

lemma move_to_unit {z t : F} (ha : a≤32) (hb : b≤32) (hn : 2*z≠0)
    (hp : FullRows P S B L E) (hl : (X+C z)^a∣P+C t) (hr : (X-C z)^b∣P-C t) :
    ∃ c : AtUnit F a b, c.θ=2*t*((2*z)⁻¹)^32 := by
  let d := 2*z
  let k := d⁻¹
  let U := taylor (-z) P+C t
  have hk : k≠0 := inv_ne_zero hn
  have hU := (hp.translate (-z)).shift t
  have hu : U.natDegree=32 :=
    natDegree_eq_of_le_of_coeff_ne_zero hU.degP (by rw [hU.topP];exact one_ne_zero)
  have h1 : X^a ∣ U := by
    obtain ⟨A,hA⟩ := hl
    have he := congrArg (taylor (-z)) hA
    rw [map_add,taylor_C,taylor_mul,taylor_pow,map_add,taylor_X,taylor_C,map_neg,
      ← sub_eq_add_neg,sub_add_cancel] at he
    exact ⟨_,he⟩
  have h2 : (X-C d)^b ∣ U-C (2*t) := by
    obtain ⟨A,hA⟩ := hr
    have he := congrArg (taylor (-z)) hA
    rw [map_sub,taylor_C,taylor_mul,taylor_pow,map_sub,taylor_X,taylor_C,
      show X+C (-z)-C z=X-C d by unfold d;rw [map_neg,map_mul,map_ofNat];ring] at he
    rw [show U-C (2*t)=taylor (-z) P-C t by unfold U;rw [map_mul,map_ofNat];ring]
    exact ⟨_,he⟩
  have h3 := scaled_factor k ha (by rw [natDegree_X_pow]) hu h1
  have h4 := scaled_factor k hb (by rw [natDegree_pow,natDegree_X_sub_C,mul_one])
    (by rw [natDegree_sub_C,hu]) h2
  have hx := dil_pow k (natDegree_X_le (R:=F)) a
  have hy := dil_pow k (natDegree_X_sub_C d).le b
  rw [mul_one,dil_X] at hx
  rw [mul_one,dil_sub k natDegree_X_le (by rw [natDegree_C];decide),dil_X,dil_C,
    pow_one,show d*k=1 from mul_inv_cancel₀ hn,map_one] at hy
  rw [hx] at h3
  rw [hy,dil_sub k hu.le (by rw [natDegree_C];decide),dil_C] at h4
  exact ⟨⟨2*t*k^32,_,_,_,_,_,hU.dilate hk,h3,h4⟩,rfl⟩

lemma LocalData.unit {K : Type*} [Field K] {V : ValuationSubring K}
    [CharP (ResidueField V) 13] (c : LocalData V a b) (ha : a≤32) (hb : b≤32)
    (hz : residue V c.z≠0) :
    ∃ d : AtUnit (ResidueField V) a b, d.θ=2*residue V c.t*((2*residue V c.z)⁻¹)^32 := by
  have hL := Polynomial.map_dvd (residue V) c.left
  have hR := Polynomial.map_dvd (residue V) c.right
  simp only [Polynomial.map_pow,Polynomial.map_add,Polynomial.map_sub,Polynomial.map_X,
    Polynomial.map_C] at hL hR
  have h2 : (2:ResidueField V)≠0 := by
    exact_mod_cast (show ((2:ℕ):ResidueField V)≠0 from fun he =>
      (by decide : ¬13 ∣ 2) ((CharP.cast_eq_zero_iff _ 13 _).mp he))
  exact move_to_unit ha hb (mul_ne_zero h2 hz) (c.prog.map (residue V)).full hL hR

end MF01.LastGate
