import NLA.MF01.TwinsFrame

/-! Remove the value correction, then lift the two coprime
clusters without assuming simple roots within either cluster. -/
open Polynomial IsLocalRing
namespace MF01.LastGate.ContactLift.Ends.Twins
variable {V : ValuationSubring AlgClosureReal} {c : IntegralUnit V 12 14}
local notation "π" => residue V

lemma lift_x {M : V[X]} {n : ℕ} {W : (ResidueField V)[X]} (hm : M.Monic)
    (he : M.map π=X^n*W) :
    ∃ U Z : V[X], M=U*Z ∧ U.Monic ∧ Z.Monic ∧ U.map π=X^n ∧ Z.map π=W := by
  induction n generalizing M with
  | zero =>
    rw [pow_zero,one_mul] at he
    exact ⟨1,M,(one_mul _).symm,monic_one,hm,by rw [Polynomial.map_one,pow_zero],he⟩
  | succ n ih =>
    have he' : M.map π=(X-C 0)*(X^n*W) := by rw [he,map_zero,sub_zero,pow_succ',mul_assoc]
    obtain ⟨u,L,hu,hM,hl,hL⟩ := Hermite19.peel_root π hm he'
    obtain ⟨U,Z,heq,hU,hZ,hu0,hz0⟩ := ih hl hL
    refine ⟨(X-C u)*U,Z,by rw [hM,heq,mul_assoc],(monic_X_sub_C u).mul hU,hZ,?_,hz0⟩
    rw [Polynomial.map_mul,Polynomial.map_sub,Polynomial.map_X,Polynomial.map_C,
      hu,map_zero,sub_zero,hu0,pow_succ']

structure Blocks (f : Frame c) where
  L : V[X]
  R : V[X]
  H : V[X]
  monicL : L.Monic
  monicR : R.Monic
  redL : L.map π=X^16
  redR : R.map π=(X-1)^16
  low : X^12∣L
  high : (X-1)^14∣R
  left : X^12∣H
  right : (X-1)^14∣H-1
  eqn : c.P=L*R+C c.θ*H

theorem blocks (f : Frame c) : Nonempty (Blocks f) := by
  have hm := (monic_X (R:=V)).pow 12
  have hn := (Triple.y_monic V).pow 14
  have hi : (X:V[X])^12*(X-1)^14≠1 := by
    intro he;simpa using congrArg (eval 0) he
  have hc : IsCoprime (((X:V[X])^12).map π) (((X-1:V[X])^14).map π) := by
    simp only [Polynomial.map_pow,Polynomial.map_X,Polynomial.map_sub,Polynomial.map_one]
    exact coprime01.pow
  obtain ⟨H,M,he,hx,hy,hd⟩ := Pair.join_mod c.ne hm hn hi hc c.left c.right
  have ht : π c.θ=0 := by rw [f.value,map_mul,f.tiny,zero_mul]
  have h0 := congrArg (Polynomial.map π) he
  simp only [f.output,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_X,
    Polynomial.map_sub,Polynomial.map_one,Polynomial.map_C,ht,map_zero,zero_mul,add_zero] at h0
  have hM : M.map π=X^4*(X-1)^2 := by
    apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 12 X_ne_zero) (pow_ne_zero 14 one_ne_X))
    rw [← h0];ring
  have hp := monic_of_natDegree_le_of_coeff_eq_one 32 c.prog.degP c.prog.topP
  have hp' := natDegree_eq_of_le_of_coeff_ne_zero c.prog.degP (c.prog.topP.trans_ne one_ne_zero)
  have hH : (C c.θ*H).natDegree<c.P.natDegree := by
    rw [hm.natDegree_mul hn,natDegree_X_pow,
      show ((X-1:V[X])^14).natDegree=14 by
        rw [← (hn.natDegree_map π),Polynomial.map_pow,Polynomial.map_sub,
          Polynomial.map_X,Polynomial.map_one,deg_right]] at hd
    exact (natDegree_C_mul_le _ _).trans_lt (by omega)
  have m := hp.sub_of_left (degree_lt_degree hH)
  rw [he,add_sub_cancel_right] at m
  obtain ⟨U,Z,hM',hU,hZ,hu,hz⟩ := lift_x ((hm.mul hn).of_mul_monic_left m) hM
  refine ⟨⟨X^12*U,(X-1)^14*Z,H,hm.mul hU,hn.mul hZ,?_,?_,dvd_mul_right _ _,
    dvd_mul_right _ _,hx,hy,?_⟩⟩
  · rw [Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_X,hu,← pow_add]
  · rw [Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_sub,Polynomial.map_X,
      Polynomial.map_one,hz,← pow_add]
  rw [he,hM'];ring

end MF01.LastGate.ContactLift.Ends.Twins
