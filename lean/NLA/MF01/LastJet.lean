import NLA.MF01.LastDiv

/-! The first column of the three quadratic tests uses positions
10 through 13 of a tenth power. -/
open Polynomial
namespace MF01.LastGate
variable {F : Type*} [Field F] [CharP F 13] {a b : ℕ}

noncomputable def correction (U : F[X]) (d : F) :=
    (U.coeff 1)^13+halfLift U d

noncomputable def jCoeff (U : F[X]) (d : F) (i : ℕ) :=
    -(2*(U^10).coeff (i+8))+(if i=5 then correction U d else 0)

namespace Core

lemma jet (r : Core F a b) :
    X^14∣reflect 16 (r.B^2-r.S)*r.divB-
      (C 2*(reflect 8 r.B-r.top^10)+C (correction r.top r.d)*X^13) := by
  let V := reflect 8 r.B
  let D := r.top
  let W := reflect 16 r.S
  let A := C ((D.coeff 1)^13)
  let Z := C (halfLift D r.d)
  have hv : V.coeff 0=1 := by
    rw [show V=reflect 8 r.B from rfl,coeff_reflect,revAt_le (by decide : 0≤8)]
    exact r.prog.topB
  have hu : (D^10).coeff 0=1 := by
    have ht : D.coeff 0=1 := r.top_const
    rw [coeff_zero_eq_eval_zero] at ht ⊢
    rw [eval_pow,ht,one_pow]
  obtain ⟨R,hr⟩ : X∣V-1 := by rw [X_dvd_iff,coeff_sub,hv,coeff_one_zero,sub_self]
  obtain ⟨T,ht⟩ : X∣D^10-1 := by rw [X_dvd_iff,coeff_sub,hu,coeff_one_zero,sub_self]
  obtain ⟨M,hm⟩ : X^10∣V-D^10 := r.rootB
  obtain ⟨N,hn⟩ : X^10∣V*D^3-1 := r.reciprocal
  obtain ⟨P,hp⟩ : X^20∣W-approxS D r.d r.θ := r.rootS
  obtain ⟨Q,hq⟩ : ∃ Q, D^13=1+A*X^13+X^26*Q := frob_start r.top_const
  change W-(D^7*(1-Z*X^13)+C (r.θ/2)*X^19)=X^20*P at hp
  rw [reflect_sub,sq,reflect_mul _ _ r.prog.degB r.prog.degB,
    correction,map_add,map_ofNat]
  refine ⟨X^6*M*N+X^12*V*Q+A*R+Z*T-D^3*(X^6*P+C (r.θ/2)*X^5),?_⟩
  change (V*V-W)*D^3-(2*(V-D^10)+(A+Z)*X^13)=_
  linear_combination (V*D^3-1)*hm+X^10*M*hn+V*hq-D^3*hp+A*X^13*hr+Z*X^13*ht

lemma j_val (r : Core F a b) {i : ℕ} (hl : 0< i) (hi : i<6) :
    (reflect 8 (r.B^2-r.S)*r.divB).coeff i=jCoeff r.top r.d i := by
  have he := coeff_dvd_sub r.jet (show i+8<14 by omega)
  have hz : (reflect 8 r.B).coeff (i+8)=0 := coeff_eq_zero_of_natDegree_lt
    (natDegree_reflect_le.trans_lt (max_lt (by omega) (r.prog.degB.trans_lt (by omega))))
  rw [rev_pad 8 (r.prog.degJ.trans (by decide : 6≤8)),mul_right_comm,
    coeff_mul_X_pow,coeff_add,coeff_C_mul,coeff_sub,hz,zero_sub,
    coeff_C_mul_X_pow,mul_neg] at he
  simpa only [jCoeff,show i+8=13 ↔ i=5 by omega] using he

end Core
end MF01.LastGate
