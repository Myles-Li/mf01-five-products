import NLA.MF01.LastNine

/-! At a collision the leading quotient still has degree nine, and
its two lowest coefficients vanish. The distance variable is 0 or 1. -/
open Polynomial IsLocalRing
namespace MF01.LastGate

variable {F : Type*} [Field F] {a b : ℕ}

def Covered (a b : ℕ) := (a=10 ∧ b=17) ∨ (a=11 ∧ b=16) ∨ Pair26 a b

noncomputable def universal (d θ : F) (D : F[X]) :=
  X^10*(X-C d)^13*D+C θ*X^13

structure Core (F : Type*) [Field F] (a b : ℕ) where
  d : F
  θ : F
  D : F[X]
  S : F[X]
  B : F[X]
  L : F[X]
  E : F[X]
  monic : D.Monic
  degree : D.natDegree=9
  prog : FullRows (universal d θ D) S B L E
  cases : (d=1 ∧ X^(a-10)∣D ∧ (X-1)^(b-13)∣D+C θ*X^3) ∨
    (d=0 ∧ X^2∣D ∧ (a+b=27 → X^3∣D) ∧ (a≠13 → θ=0) ∧ (D≠X^9 ∨ θ≠0))

noncomputable def Nine.core (c : Nine F a b) : Core F a b where
  d := 1
  θ := c.θ
  D := c.D
  S := c.S
  B := c.B
  L := c.L
  E := c.E
  monic := c.monic
  degree := c.degree
  prog := by rw [universal,map_one];exact c.prog
  cases := .inl ⟨rfl,c.left,c.right⟩

namespace LocalData
variable {K : Type*} [Field K] [CharZero K] {V : ValuationSubring K}
    [CharP (ResidueField V) 13] (c : LocalData V a b)
local notation "π" => residue V

lemma collision26 (hp : Pair26 a b) (hz : π c.z=0) :
    ∃ h : ResidueField V, π c.t=0 ∧ (a≠13 → h=0) ∧
      c.P.map π=X^26*c.Q.map π+C (π (c.U.coeff 25))*X^25+C h*X^13 := by
  obtain ⟨h,he,ht⟩ := c.reduce26 hp
  have hs : a+b=26 := by unfold Pair26 at hp;omega
  refine ⟨h,by rw [ht,hz,zero_pow (by decide : 13≠0),mul_zero],?_,?_⟩
  · intro hn
    rcases hp with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · rw [c.off_center he ht,hz,mul_zero,zero_pow (by decide : 12≠0),mul_zero]
    · exact (hn rfl).elim
  · rw [c.split_output,Polynomial.map_add,Polynomial.map_mul,block_map,he,hz]
    simp only [block,map_zero,add_zero,sub_zero,← pow_add,hs]
    ring

lemma collision_model (hp : Covered a b) (hz : π c.z=0) :
    ∃ (D : (ResidueField V)[X]) (θ : ResidueField V), π c.t=0 ∧
      c.P.map π=universal 0 θ D ∧ X^2∣D ∧ (a+b=27 → X^3∣D) ∧ (a≠13 → θ=0) := by
  by_cases hs : a+b=27
  · have ha : 1≤a := by unfold Covered Pair26 at hp;omega
    have hb : 14≤b := by unfold Covered Pair26 at hp;omega
    obtain ⟨ht,hu⟩ := c.reduced_values ha hb hs
    rw [hz,zero_pow (by decide : 26≠0),mul_zero] at ht hu
    let D := X^3*(X*c.Q.map π+C (π (c.U.coeff 26)))
    have hd : X^3∣D := dvd_mul_right _ _
    refine ⟨D,0,ht,?_,(pow_dvd_pow _ (by decide : 2≤3)).trans hd,fun _ => hd,fun _ => rfl⟩
    rw [c.reduced_poly ha hb hs,hz,hu]
    unfold D
    simp only [universal,template,block,map_zero,add_zero,sub_zero,← pow_add,hs,
      zero_pow (by decide : 13≠0),mul_zero,zero_mul]
    ring
  · have h : Pair26 a b := by unfold Covered at hp;rcases hp with h|h|h <;> first | assumption | omega
    obtain ⟨θ,ht,hθ,he⟩ := c.collision26 h hz
    refine ⟨X^2*(X*c.Q.map π+C (π (c.U.coeff 25))),θ,ht,?_,dvd_mul_right _ _,
      fun h' => (hs h').elim,hθ⟩
    rw [he,universal,map_zero,sub_zero]
    ring

lemma core_collision (hp : Covered a b) (hz : π c.z=0) :
    ∃ r : Core (ResidueField V) a b, r.d=0 ∧
      universal r.d r.θ r.D=c.P.map π := by
  obtain ⟨D,θ,ht,he,h2,h3,hθ⟩ := c.collision_model hp hz
  have hh := (c.prog.map π).full
  have hm := monic_of_natDegree_le_of_coeff_eq_one 32 hh.degP hh.topP
  have hd : (c.P.map π).natDegree=32 :=
    natDegree_eq_of_le_of_coeff_ne_zero hh.degP (by rw [hh.topP];exact one_ne_zero)
  have hn : (C θ*X^13).natDegree < (c.P.map π).natDegree := by
    exact (natDegree_C_mul_le _ _).trans_lt (by rw [hd,natDegree_X_pow];decide)
  have he' : c.P.map π-C θ*X^13=X^23*D := by
    rw [he,universal,map_zero,sub_zero,add_sub_cancel_right,← pow_add]
  have hm' := hm.sub_of_left (degree_lt_degree hn)
  have hd' := natDegree_sub_eq_left_of_natDegree_lt hn
  rw [he'] at hm'
  have hmD := (monic_X.pow 23).of_mul_monic_left hm'
  rw [he',hd,(monic_X.pow 23).natDegree_mul hmD,natDegree_X_pow] at hd'
  have hN : D≠X^9 ∨ θ≠0 := by
    by_contra! h
    have hP : c.P.map π=X^32 := by
      rw [he,h.1,h.2,universal,map_zero,sub_zero,zero_mul,add_zero,← pow_add,← pow_add]
    rcases c.norm with h|h|⟨i,hi,h⟩
    · exact zero_ne_one (hz.symm.trans h)
    · exact zero_ne_one (ht.symm.trans h)
    · rw [← coeff_map,hP,coeff_X_pow,if_neg hi.ne] at h
      exact zero_ne_one h
  rw [he] at hh
  exact ⟨⟨0,θ,D,_,_,_,_,hmD,by omega,hh,.inr ⟨rfl,h2,h3,hθ,hN⟩⟩,rfl,he.symm⟩

include c in
theorem core (hp : Covered a b) :
    ∃ r : Core (ResidueField V) a b,
      (r.d=0 ∧ π c.z=0 ∧ universal r.d r.θ r.D=c.P.map π) ∨
      (r.d=1 ∧ π c.z≠0 ∧ r.θ=2*π c.t*((2*π c.z)⁻¹)^32) := by
  by_cases hz : π c.z=0
  · obtain ⟨r,hr,he⟩ := c.core_collision hp hz
    exact ⟨r,.inl ⟨hr,hz,he⟩⟩
  unfold Covered Pair26 at hp
  obtain ⟨d,hd⟩ := c.unit (by omega) (by omega) hz
  obtain ⟨r,hr,_⟩ := d.to_nine (by omega) (by omega) (by omega) (by omega)
  exact ⟨r.core,.inr ⟨rfl,hz,hr.trans hd⟩⟩

end LocalData
end MF01.LastGate
