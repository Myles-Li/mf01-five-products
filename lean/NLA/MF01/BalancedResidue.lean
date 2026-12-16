import NLA.MF01.BalancedInput

/-! Two genuinely different residue forms. The second retains both
    varying coefficients at the collision, including a nonzero x^25. -/
open Polynomial IsLocalRing
namespace MF01.LastGate.Balanced

variable {F : Type*} [Field F]

noncomputable def frob (z γ : F) (M : F[X]) :=
  (X^26-C (z^26))*M+C γ*X^13

noncomputable def exceptional (v γ : F) (M : F[X]) :=
  X^26*M+C v*X^25+C γ*X^13

structure FrobRows (z γ : F) (M : F[X]) : Prop where
  monic : M.Monic
  degree : M.natDegree=6
  rows : ∃ s b l e, FullRows (frob z γ M) s b l e

structure ExceptionalRows (v γ : F) (M : F[X]) : Prop where
  nonzero : v≠0
  monic : M.Monic
  degree : M.natDegree=6
  rows : ∃ s b l e, FullRows (exceptional v γ M) s b l e

lemma block13 [CharP F 13] (z : F) : block z 13 13=X^26-C (z^26) := by
  have : Fact (Nat.Prime 13) := ⟨by decide⟩
  rw [block_eq,sub_pow_char,← pow_mul,← map_pow,← pow_mul]

variable {K : Type*} [Field K] [CharZero K] {V : ValuationSubring K}
  [CharP (ResidueField V) 13] (c : LocalData V 13 13)
local notation "π" => residue V

noncomputable def v := π (c.U.coeff 25)
noncomputable def γ := π (B c)

lemma reduced_U : c.U.map π=C (v c)*X^25+C (γ c)*X^13 ∧ π c.t=γ c*(π c.z)^13 := by
  obtain ⟨h,he,ht⟩ := c.reduce26 (.inr ⟨rfl,rfl⟩)
  have he' : c.U.map π=C (v c)*X^25+C h*X^13 := by
    rw [he,v]
    rcases c.balanced_constraint with hg|hz
    · simp [hg]
    rw [hz,block,map_zero,add_zero,sub_zero,← pow_add]
  have hh : γ c=h := by
    rw [γ,mod_B,← coeff_map,he',coeff_add,coeff_C_mul_X_pow,coeff_C_mul_X_pow,
      if_neg (by decide),if_pos rfl,zero_add]
  rw [hh]
  exact ⟨he',ht⟩

lemma reduced_P : c.P.map π=(X^26-C ((π c.z)^26))*(c.Q.map π)+
    C (v c)*X^25+C (γ c)*X^13 := by
  rw [c.split_output,Polynomial.map_add,Polynomial.map_mul,block_map,block13,
    (reduced_U c).1,add_comm,add_assoc]

lemma marked : π c.z≠0 ∨ v c≠0 ∨ γ c≠0 ∨ c.Q.map π≠X^6 := by
  by_contra! h
  obtain ⟨hz,hv,hg,hQ⟩ := h
  have ht := (reduced_U c).2
  rw [hg,zero_mul] at ht
  have hP := reduced_P c
  rw [hz,hv,hg,hQ,zero_pow (by decide),map_zero,sub_zero,zero_mul,zero_mul,
    add_zero,add_zero,← pow_add] at hP
  rcases c.norm with he|he|⟨i,hi,he⟩
  · exact zero_ne_one (hz.symm.trans he)
  · exact zero_ne_one (ht.symm.trans he)
  rw [← coeff_map,hP,coeff_X_pow,if_neg hi.ne] at he
  exact zero_ne_one he

def Regular : Prop :=
  v c=0 ∧ (π c.z≠0 ∨ γ c≠0 ∨ c.Q.map π≠X^6) ∧
  c.P.map π=frob (π c.z) (γ c) (c.Q.map π) ∧
  FrobRows (π c.z) (γ c) (c.Q.map π)

def Exceptional : Prop :=
  π c.z=0 ∧ v c≠0 ∧ π c.t=0 ∧
  c.P.map π=exceptional (v c) (γ c) (c.Q.map π) ∧
  ExceptionalRows (v c) (γ c) (c.Q.map π)

lemma regular (hv : v c=0) : Regular c := by
  have hh := marked c
  have hP : c.P.map π=frob (π c.z) (γ c) (c.Q.map π) := by
    rw [reduced_P,hv,map_zero,zero_mul,add_zero,frob]
  have h := (c.prog.map π).full
  rw [hP] at h
  have hm := c.monicQ (by decide) (by decide)
  refine ⟨hv,?_,hP,hm.map π,by rw [hm.natDegree_map,c.degQ],_,_,_,_,h⟩
  exact hh.imp_right fun e => e.resolve_left (not_not.mpr hv)

lemma irregular (hv : v c≠0) : Exceptional c := by
  have hz := c.balanced_constraint.resolve_left hv
  have ht := (reduced_U c).2
  rw [hz,zero_pow (by decide),mul_zero] at ht
  have hP : c.P.map π=exceptional (v c) (γ c) (c.Q.map π) := by
    rw [reduced_P,hz,zero_pow (by decide),map_zero,sub_zero,exceptional]
  have h := (c.prog.map π).full
  rw [hP] at h
  have hm := c.monicQ (by decide) (by decide)
  exact ⟨hz,hv,ht,hP,hv,hm.map π,by rw [hm.natDegree_map,c.degQ],_,_,_,_,h⟩

theorem alternatives : Regular c ∨ Exceptional c := by
  by_cases hv : v c=0
  · exact .inl (regular c hv)
  exact .inr (irregular c hv)

end MF01.LastGate.Balanced
