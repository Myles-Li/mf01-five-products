import NLA.MF01.CollisionFirst13

/-! A single normalization for both colliding degree-seven charts. -/
open Polynomial
namespace MF01.LastGate
variable {F : Type*} [Field F] {a b : ℕ}

lemma dil_X_power (z : F) (k : ℕ) : dil z k (X^k)=X^k := by
  simpa only [mul_one,dil_X] using dil_pow z (natDegree_X_le (R:=F)) k

lemma dil_collision (z θ : F) {D : F[X]} (hd : D.natDegree≤9) :
    dil z 32 (universal 0 θ D)=universal 0 (θ*z^19) (dil z 9 D) := by
  have hr : (X^(23:ℕ):F[X]).natDegree≤23 := (natDegree_X_pow _).le
  have hl : (X^(13:ℕ):F[X]).natDegree≤13 := (natDegree_X_pow _).le
  simp only [universal,map_zero,sub_zero,← pow_add,show 10+13=23 by decide]
  rw [dil_add z (natDegree_mul_le_of_le hr hd)
    ((natDegree_C_mul_le _ _).trans (hl.trans (by decide))),
    dil_mul z hr hd,dil_X_power,dil_mul_C_left z 19 θ hl,dil_X_power]

lemma dil_dvd {D : F[X]} (hd : D.natDegree≤9) (z : F) {n : ℕ} (h : X^n∣D) :
    X^n∣dil z 9 D := by
  rw [X_pow_dvd_iff]
  intro i hi
  rw [dil_coeff z hd,X_pow_dvd_iff.mp h i hi,zero_mul]

namespace Core

lemma reverse_dilation (r : Core F a b) (z : F) {i : ℕ} (hi : i≤9) :
    (reflect 9 (dil z 9 r.D)).coeff i=r.top.coeff i*z^i := by
  rw [top,coeff_reflect,coeff_reflect,revAt_le hi,dil_coeff z r.degree.le,
    Nat.sub_sub_self hi]

theorem normalized_collision [CharP F 13] (r : Core F a b) (hd : r.d=0)
    (hu : r.top.natDegree=7) :
    ∃ s : Core F a b, s.d=0 ∧ s.top.natDegree=7 ∧ s.top.coeff 1=1 ∧
      s.top.coeff 7≠0 ∧ s.θ=r.θ*((r.top.coeff 1)⁻¹)^19 ∧
      (∀ i≤7, s.top.coeff i=r.top.coeff i*((r.top.coeff 1)⁻¹)^i) := by
  let z := (r.top.coeff 1)⁻¹
  have hf := r.collision_first hd hu
  have hn : z≠0 := inv_ne_zero hf
  have hprog := r.prog.dilate hn
  rw [hd,dil_collision z _ r.degree.le] at hprog
  let D := dil z 9 r.D
  have h9 : D.natDegree≤9 := (dil_deg _ _ _).trans r.degree.le
  have ht : D.coeff 9=1 := by
    rw [show D=dil z 9 r.D from rfl,dil_coeff z r.degree.le,Nat.sub_self,pow_zero,mul_one]
    simpa only [r.degree] using r.monic.coeff_natDegree
  have h1 : (reflect 9 D).coeff 1=1 := by
    rw [show D=dil z 9 r.D from rfl,r.reverse_dilation z (by decide : 1≤9),pow_one]
    exact mul_inv_cancel₀ hf
  have h7 : (reflect 9 D).coeff 7≠0 := by
    rw [show D=dil z 9 r.D from rfl,r.reverse_dilation z (by decide : 7≤9)]
    refine mul_ne_zero ?_ (pow_ne_zero 7 hn)
    have hr : r.top≠0 := by intro he;rw [he,natDegree_zero] at hu;contradiction
    rw [←hu]
    exact leadingCoeff_ne_zero.mpr hr
  obtain ⟨-,h2,h3,hθ,-⟩ := r.cases.resolve_left
    (fun h => zero_ne_one (hd.symm.trans h.1))
  have ht' := natDegree_eq_of_le_of_coeff_ne_zero h9 (ht.trans_ne one_ne_zero)
  have hx : D≠X^9 := by
    intro he
    rw [he,rev_power,coeff_one,if_neg (by decide : 1≠0)] at h1
    exact zero_ne_one h1
  let s : Core F a b := ⟨0,r.θ*z^19,D,_,_,_,_,monic_of_natDegree_le_of_coeff_eq_one 9 h9 ht,
    ht',hprog,.inr ⟨rfl,dil_dvd r.degree.le z h2,
      fun hh => dil_dvd r.degree.le z (h3 hh),fun ha => by rw [hθ ha,zero_mul],.inl hx⟩⟩
  exact ⟨s,rfl,natDegree_eq_of_le_of_coeff_ne_zero (rev_drop ht'
    (dil_dvd r.degree.le z h2)) h7,h1,h7,rfl,fun _ hi => r.reverse_dilation z (by omega)⟩

end Core
end MF01.LastGate
