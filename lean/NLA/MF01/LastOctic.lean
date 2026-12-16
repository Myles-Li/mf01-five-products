import NLA.MF01.StrictShared

/-! For fixed separation flag the monic octic B determines D, S, θ, L,
and E. This statement does not assert uniqueness of the projective root. -/
open Polynomial
namespace MF01.LastGate
variable {F : Type*} [Field F] [CharP F 13] {a b a' b' : ℕ}

lemma universal_low (d θ : F) {D : F[X]} (hd : D.natDegree=9) :
    (universal d θ D-X^23*D).natDegree≤19 := by
  have : Fact (Nat.Prime 13) := ⟨by decide⟩
  have he : universal d θ D-X^23*D=C θ*X^13-C (d^13)*(X^10*D) := by
    rw [universal,sub_pow_char (p:=13),map_pow]
    ring
  rw [he]
  refine (natDegree_sub_le _ _).trans (max_le ((natDegree_C_mul_le _ _).trans ?_)
    ((natDegree_C_mul_le _ _).trans ?_))
  · rw [natDegree_X_pow];decide
  · apply natDegree_mul_le.trans
    rw [hd,natDegree_X_pow]

namespace Core

lemma fourth_high (r : Core F a b) : (r.B^4-X^23*r.D).natDegree≤22 := by
  let p := universal r.d r.θ r.D
  have hb : (r.B^2).natDegree≤16 := by rw [sq];exact natDegree_mul_le_of_le r.prog.degB r.prog.degB
  have h1 : ((r.B^2+r.S)*(r.B^2-r.S)).natDegree≤22 :=
    natDegree_mul_le_of_le (natDegree_add_le_of_degree_le hb r.prog.degS) r.prog.degJ
  have h2 : (r.S^2-p).natDegree≤22 := r.prog.degG.trans (by decide)
  have h3 : (p-X^23*r.D).natDegree≤22 :=
    (universal_low _ _ r.degree).trans (by decide)
  rw [show r.B^4-X^23*r.D=(r.B^2+r.S)*(r.B^2-r.S)+(r.S^2-p)+(p-X^23*r.D) by ring]
  exact natDegree_add_le_of_degree_le (natDegree_add_le_of_degree_le h1 h2) h3

theorem d_coeff (r : Core F a b) (i : ℕ) :
    r.D.coeff i=(r.B^4).coeff (i+23) := by
  have he := coeff_eq_zero_of_natDegree_lt (r.fourth_high.trans_lt
    (show 22 < i+23 by omega))
  rw [coeff_sub,coeff_X_pow_mul,sub_eq_zero] at he
  exact he.symm

lemma same_s {r : Core F a b} {q : Core F a' b'} (hd : r.d=q.d) (hD : r.D=q.D) :
    r.S=q.S := by
  have h : (r.S^2-q.S^2).natDegree≤13 := by
    let p := universal r.d r.θ r.D
    let t := universal q.d q.θ q.D
    have h1 : (p-t).natDegree≤13 := by
      have he : p-t=C (r.θ-q.θ)*X^13 := by
        unfold p t universal
        rw [hd,hD,map_sub]
        ring
      rw [he]
      exact (natDegree_C_mul_le _ _).trans (natDegree_X_pow 13).le
    have h2 : (r.S^2-p).natDegree≤13 := r.prog.degG.trans (by decide)
    have h3 : (q.S^2-t).natDegree≤13 := q.prog.degG.trans (by decide)
    rw [show r.S^2-q.S^2=(r.S^2-p)+(p-t)-(q.S^2-t) by ring]
    exact (natDegree_sub_le _ _).trans (max_le (natDegree_add_le_of_degree_le h2 h1) h3)
  have ho : (2:F)≠0 := by
    exact_mod_cast (show ((2:ℕ):F)≠0 from fun h =>
      (by decide : ¬13 ∣ 2) ((CharP.cast_eq_zero_iff _ 13 _).mp h))
  have hs : (r.S+q.S).natDegree=16 := by
    apply natDegree_eq_of_le_of_coeff_ne_zero
      (natDegree_add_le_of_degree_le r.prog.degS q.prog.degS)
    rw [coeff_add,r.prog.topS,q.prog.topS,one_add_one_eq_two]
    exact ho
  by_contra hn
  have hn' : r.S+q.S≠0 := ne_zero_of_natDegree_gt (show 0<(r.S+q.S).natDegree by omega)
  rw [sq_sub_sq,natDegree_mul hn' (sub_ne_zero.mpr hn)] at h
  omega

theorem determined {r : Core F a b} {q : Core F a' b'} (hd : r.d=q.d) (hb : r.B=q.B) :
    r.D=q.D ∧ r.S=q.S ∧ r.θ=q.θ ∧ r.L=q.L ∧ r.E=q.E := by
  have hD : r.D=q.D := by
    ext i
    rw [r.d_coeff,q.d_coeff,hb]
  have hs := same_s hd hD
  have ht : r.θ=q.θ := by rw [r.theta_eq,q.theta_eq,hs,hd,hD]
  have he := r.prog.quotient
  rw [hs,hd,ht,hD,hb,q.prog.quotient] at he
  have hx : q.B*(r.L-q.L)=q.E-r.E := by linear_combination -he
  have hl : r.L=q.L := by
    by_contra hn
    have hdeg : (q.B*(r.L-q.L)).natDegree≤8 := by
      rw [hx]
      exact (natDegree_sub_le _ _).trans (max_le q.prog.degE r.prog.degE)
    have hq : q.B.natDegree=8 := natDegree_eq_of_le_of_coeff_ne_zero
      q.prog.degB (by rw [q.prog.topB];exact one_ne_zero)
    have hne : q.B≠0 := ne_zero_of_natDegree_gt (show 0<q.B.natDegree by omega)
    rw [natDegree_mul hne (sub_ne_zero.mpr hn),hq] at hdeg
    have heq := eq_C_of_natDegree_eq_zero (show (r.L-q.L).natDegree=0 by omega)
    rw [coeff_sub,r.prog.zeroL,q.prog.zeroL,sub_zero,map_zero] at heq
    exact hn (sub_eq_zero.mp heq)
  rw [hl] at he
  exact ⟨hD,hs,ht,hl,(add_left_cancel he).symm⟩

end Core
end MF01.LastGate
