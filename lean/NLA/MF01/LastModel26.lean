import NLA.MF01.LastBlock26

open Polynomial IsLocalRing
namespace MF01.LastGate
variable {F : Type*} [Field F]

noncomputable def form26 (a b : ℕ) (z g h : F) (Q : F[X]) :=
  block z a b*Q+C g*block z 12 13+C h*X^13

structure Model26 (F : Type*) [Field F] (a b : ℕ) where
  z : F
  g : F
  h : F
  Q : F[X]
  S : F[X]
  B : F[X]
  L : F[X]
  E : F[X]
  monic : Q.Monic
  degree : Q.natDegree=6
  nontrivial : z≠0 ∨ g≠0 ∨ h≠0 ∨ Q≠X^6
  off_center : a=12 → h= -g*(2*z)^12
  balanced : a=13 → g=0 ∨ z=0
  rows : FullRows (form26 a b z g h Q) S B L E

namespace LocalData
variable {K : Type*} [Field K] [CharZero K] {V : ValuationSubring K}
    [CharP (ResidueField V) 13] {a b : ℕ} (c : LocalData V a b)
local notation "π" => residue V

lemma reduce26 (hp : Pair26 a b) : ∃ h : ResidueField V,
    c.U.map π=C (π (c.U.coeff 25))*block (π c.z) 12 13+C h*X^13 ∧
    π c.t=h*(π c.z)^13 := by
  obtain ⟨h,r,he⟩ := c.rem26 hp
  obtain ⟨hL,hR⟩ := c.values (by unfold Pair26 at hp;omega) (by unfold Pair26 at hp;omega)
  have hl := congrArg π hL
  have hr := congrArg π hR
  rw [← eval_map_apply,map_neg,map_neg,he] at hl
  rw [← eval_map_apply,he] at hr
  simp only [block,eval_add,eval_sub,eval_mul,eval_pow,eval_X,eval_C,
    neg_add_cancel,sub_self,zero_pow (by decide : 12≠0),zero_pow (by decide : 13≠0),
    zero_mul,mul_zero,zero_add] at hl hr
  have h2 : (2:ResidueField V)≠0 := by
    exact_mod_cast (show ((2:ℕ):ResidueField V)≠0 from fun h =>
      (by decide : ¬13 ∣ 2) ((CharP.cast_eq_zero_iff _ 13 _).mp h))
  have h0 : r=0 := by
    apply mul_left_cancel₀ h2
    linear_combination hl+hr
  rw [h0,map_zero,add_zero] at he
  rw [h0,add_zero] at hr
  exact ⟨h,he,hr.symm⟩

omit [CharZero K] in
lemma off_center (c : LocalData V 12 14) {h : ResidueField V}
    (he : c.U.map π=C (π (c.U.coeff 25))*block (π c.z) 12 13+C h*X^13)
    (ht : π c.t=h*(π c.z)^13) : h= -(π (c.U.coeff 25))*(2*π c.z)^12 := by
  have : Fact (Nat.Prime 13) := ⟨by decide⟩
  let z := π c.z
  let g := π (c.U.coeff 25)
  have hd := Polynomial.map_dvd π c.rem_right
  rw [Polynomial.map_pow,Polynomial.map_sub,Polynomial.map_X,Polynomial.map_C,
    Polynomial.map_sub,Polynomial.map_C,he,ht] at hd
  have hh : C g*block z 12 13+C h*X^13-C (h*z^13)=
      (C g*(X+C z)^12+C h)*(X-C z)^13 := by
    rw [block,sub_pow_char (p:=13),map_mul,map_pow]
    ring
  rw [hh] at hd
  obtain ⟨D,hD⟩ := hd
  have hf : X-C z ∣ C g*(X+C z)^12+C h := by
    refine ⟨D,mul_right_cancel₀ ((monic_X_sub_C z).pow 13).ne_zero ?_⟩
    rw [hD,show (X-C z)^14=(X-C z)*(X-C z)^13 from pow_succ' _ 13]
    ring
  have hr := dvd_iff_isRoot.mp hf
  rw [IsRoot,eval_add,eval_mul,eval_C,eval_pow,eval_add,eval_X,eval_C,eval_C,
    ← two_mul] at hr
  change h= -g*(2*z)^12
  linear_combination hr

include c in
lemma model26 (hp : Pair26 a b) : Nonempty (Model26 (ResidueField V) a b) := by
  obtain ⟨h,he,ht⟩ := c.reduce26 hp
  have hs : a+b=26 := by unfold Pair26 at hp;omega
  have hm := c.monicQ (by omega) (by omega)
  let z := π c.z
  let g := π (c.U.coeff 25)
  let D := c.Q.map π
  have hd : D.natDegree=6 := by rw [show D=c.Q.map π from rfl,hm.natDegree_map,c.degQ,hs]
  have hP : c.P.map π=form26 a b z g h D := by
    rw [c.split_output,Polynomial.map_add,Polynomial.map_mul,block_map,he,form26]
    unfold z g D
    ring
  have hn : z≠0 ∨ g≠0 ∨ h≠0 ∨ D≠X^6 := by
    by_contra! ha
    obtain ⟨hz,hg,hh,hD⟩ := ha
    rw [hh,zero_mul] at ht
    rw [hz,hg,hh,hD,form26,block,map_zero,add_zero,sub_zero,
      zero_mul,zero_mul,add_zero,add_zero,← pow_add,hs,← pow_add] at hP
    rcases c.norm with h|h|⟨i,hi,h⟩
    · exact zero_ne_one (hz.symm.trans h)
    · exact zero_ne_one (ht.symm.trans h)
    · rw [← coeff_map,hP,coeff_X_pow,if_neg hi.ne] at h
      exact zero_ne_one h
  have hf := (c.prog.map π).full
  rw [hP] at hf
  refine ⟨⟨z,g,h,D,_,_,_,_,hm.map π,hd,hn,?_,?_,hf⟩⟩
  · intro ha
    have hb : b=14 := by omega
    subst a;subst b
    exact c.off_center he ht
  · intro ha
    have hb : b=13 := by omega
    subst a;subst b
    exact c.balanced_constraint

end LocalData
end MF01.LastGate
