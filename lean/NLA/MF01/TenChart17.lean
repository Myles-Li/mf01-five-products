import NLA.MF01.TenRemainder17

/-! Normalize the first endpoint at zero. The weight-17 coefficient
and the collision-only weight-6 coefficient never occur together.
All three last-gate equations are retained. -/
open Polynomial IsLocalRing
namespace MF01.LastGate.Ten17
variable {K : Type*} [Field K] [CharZero K] {V : ValuationSubring K}
local notation "π" => residue V
variable (c : LocalData V 10 17)

noncomputable def output {F : Type*} [Field F] (Q : F[X]) (D v h : F) : F[X] :=
    X^10*(X^17-C D)*Q+C v*X^26+C h*X^17

structure Data (F : Type*) [Field F] where
  D : F
  v : F
  h : F
  Q : F[X]
  S : F[X]
  B : F[X]
  L : F[X]
  E : F[X]
  monic : Q.Monic
  deg : Q.natDegree=5
  branch : D=0 ∨ v=0
  marked : D≠0 ∨ v≠0 ∨ h≠0 ∨ Q≠X^5
  full : FullRows (output Q D v h) S B L E

variable [CharP (ResidueField V) 17]

lemma translated :
    taylor (-(π c.z)) (c.P.map π)+C (π c.t)=
      output (taylor (-(π c.z)) (c.Q.map π)) ((2*π c.z)^17)
        (π (c.U.coeff 26)) (π (c.U.coeff 17)) := by
  let _ : Fact (Nat.Prime 17) := ⟨by decide⟩
  have hv := congrArg π (c.values (by decide) (by decide)).1
  rw [← eval_map_apply,map_neg,map_neg,remainder17] at hv
  simp only [eval_add,eval_mul,eval_C,eval_pow,eval_X] at hv
  have hx : (X+C (-(π c.z))+C (π c.z):(ResidueField V)[X])=X := by rw [map_neg];ring
  have hy : (X+C (-(π c.z))-C (π c.z):(ResidueField V)[X])=X-C (2*π c.z) := by
    rw [map_neg,map_mul,map_ofNat];ring
  have he : C (π (c.U.coeff 26))*(X+C (-(π c.z)))^26=
      C (π (c.U.coeff 26))*X^26+C (π (c.U.coeff 26)*(-(π c.z))^26) := by
    rcases separate c with h|h <;> simp [h]
  rw [c.split_output,Polynomial.map_add,Polynomial.map_mul,block_map,remainder17,
    block,map_add,map_add,map_add,taylor_mul,taylor_mul,taylor_C,taylor_C,taylor_C,
    taylor_pow,taylor_pow,taylor_X,he,taylor_mul,taylor_mul,taylor_pow,taylor_pow,
    map_add,map_sub,taylor_X,taylor_C,hx,hy,sub_pow_char (p:=17),add_pow_char (p:=17),
    output]
  have hh := congrArg (C (R:=ResidueField V)) hv
  simp only [map_add,map_neg,map_mul,map_pow] at hh ⊢
  linear_combination hh

lemma marked :
    (2*π c.z)^17≠0 ∨ π (c.U.coeff 26)≠0 ∨ π (c.U.coeff 17)≠0 ∨
      taylor (-(π c.z)) (c.Q.map π)≠X^5 := by
  by_contra! hh
  obtain ⟨hd,hv,hg,hq⟩ := hh
  have h2 : (2:ResidueField V)≠0 := by
    exact_mod_cast (show ((2:ℕ):ResidueField V)≠0 from fun he =>
      (by decide : ¬17∣2) ((CharP.cast_eq_zero_iff _ 17 2).mp he))
  have hz : π c.z=0 := by by_contra hn; exact pow_ne_zero _ (mul_ne_zero h2 hn) hd
  have hL := congrArg π (c.values (by decide) (by decide)).1
  have hR := congrArg π (c.values (by decide) (by decide)).2
  rw [← eval_map_apply,map_neg,map_neg,hz,neg_zero] at hL
  rw [← eval_map_apply,hz] at hR
  have ht : π c.t=0 := by
    apply mul_left_cancel₀ h2
    linear_combination hL-hR
  have hp := translated c
  rw [hq,hv,hg,hd,ht,hz,neg_zero,taylor_zero,output,map_zero,sub_zero,zero_mul,zero_mul,
    add_zero,add_zero,add_zero,← pow_add,← pow_add] at hp
  change c.P.map π=X^32 at hp
  rcases c.norm with h|h|⟨i,hi,h⟩
  · exact zero_ne_one (hz.symm.trans h)
  · exact zero_ne_one (ht.symm.trans h)
  · rw [← coeff_map,hp,coeff_X_pow,if_neg hi.ne] at h
    exact zero_ne_one h

noncomputable def chart : Data (ResidueField V) := by
  have hm := c.monicQ (by decide) (by decide)
  have ht := ((c.prog.map π).full.translate (-(π c.z))).shift (π c.t)
  rw [translated] at ht
  refine ⟨_,_,_,_,_,_,_,_,?_,?_,?_,marked c,ht⟩
  · rw [Monic,leadingCoeff_taylor];exact hm.map π
  · rw [natDegree_taylor,hm.natDegree_map,c.degQ]
  exact (separate c).imp_left (fun hz => by rw [hz,mul_zero];norm_num)

theorem chart_of_candidate (hc : Candidate 10 17) :
    ∃ V : ValuationSubring AlgClosureReal, CharP (ResidueField V) 17 ∧
      Nonempty (LocalData V 10 17) ∧ Nonempty (Data (ResidueField V)) := by
  obtain ⟨V,hV,⟨a⟩⟩ := local_data hc (by decide) (by decide)
    (by decide : Nat.Prime 17) (by decide)
  exact ⟨V,hV,⟨a⟩,⟨chart a⟩⟩

end MF01.LastGate.Ten17
