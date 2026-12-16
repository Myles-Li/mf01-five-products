import NLA.MF01.Residue19
import Mathlib.Tactic.ComputeDegree

/-! First obstruction in the collision chart. Only the quotient and
    seventh row are needed, with no division by their leading terms. -/

open Polynomial

namespace MF01.Hermite19

variable {F : Type*} [Field F] {P S B L E : F[X]}

lemma sq_part {Q : F[X]} {d : ℕ} (h2 : (2:F) ≠ 0)
    (hS : S.coeff d = 1) (hQ : Q.coeff d = 1)
    (h1 : (S^2-P).natDegree < d) (h2' : (Q^2-P).natDegree < d) : S = Q := by
  have hc : (S+Q).coeff d ≠ 0 := by
    rw [coeff_add,hS,hQ,one_add_one_eq_two]
    exact h2
  have hs := le_natDegree_of_ne_zero hc
  have hn := ne_zero_of_natDegree_gt ((Nat.zero_le _).trans_lt (h1.trans_le hs))
  have he : ((S-Q)*(S+Q)).natDegree < d := by
    rw [show (S-Q)*(S+Q) = (S^2-P) - (Q^2-P) by ring]
    exact (natDegree_sub_le _ _).trans_lt (max_lt h1 h2')
  by_contra h
  rw [natDegree_mul (sub_ne_zero.mpr h) hn] at he
  omega

lemma sparse (u v : F) (h2 : (2:F) ≠ 0) (h36 : (36:F) ≠ 0)
    (h : Six (X^32 + C (4*u)*X^27 + C (2*v)*X^19) S B L E) : u = 0 := by
  let A : F[X] := X^16+C (2*u)*X^11-C (2*u^2)*X^6+C v*X^3+C (4*u^3)*X
  let D : F[X] := X^8+C u*X^3
  let W : F[X] := C (4*u*v)*X^14 + C (20*u^4)*X^12 - C (4*u^2*v)*X^9 -
    C (16*u^5)*X^7 + C (v^2)*X^6 + C (8*u^3*v)*X^4 + C (16*u^6)*X^2
  have hw : A^2-(X^32+C (4*u)*X^27+C (2*v)*X^19) = W := by
    dsimp [A,W]
    simp only [map_mul,map_pow,map_ofNat]
    ring
  have hA : S = A := by
    apply sq_part h2 h.topS _ (h.degG.trans_lt (by decide))
    · rw [hw]
      dsimp [W]
      compute_degree!
    · dsimp [A]
      simp only [coeff_add,coeff_sub,coeff_C_mul_X_pow,coeff_C_mul_X,coeff_X_pow]
      norm_num
  have hd : D^2-A = C (3*u^2)*X^6-C v*X^3-C (4*u^3)*X := by
    dsimp [D,A]
    simp only [map_mul,map_pow,map_ofNat]
    ring
  have hB : B = D := by
    apply sq_part h2 h.topB _ (h.degJ.trans_lt (by decide))
    · rw [hA,hd]
      compute_degree!
    · dsimp [D]
      norm_num [coeff_add,coeff_C_mul_X_pow,coeff_X_pow]
  have eq := h.quotient
  rw [hA,hB,hw] at eq
  have h12 := congrArg (fun q : F[X] => q.coeff 12) eq
  have h7 := congrArg (fun q : F[X] => q.coeff 7) eq
  have he := h.skewE
  rw [hB] at he
  have hb : D.coeff 7 = 0 := by
    dsimp [D]
    norm_num [coeff_add,coeff_C_mul_X_pow,coeff_X_pow]
  rw [hb,zero_mul] at he
  have h9 := coeff_eq_zero_of_natDegree_lt (show L.natDegree < 9 from h.degL.trans_lt (by decide))
  have he12 := coeff_eq_zero_of_natDegree_lt (show E.natDegree < 12 from h.degE.trans_lt (by decide))
  dsimp [W,D] at h12 h7
  simp only [coeff_add,coeff_sub,coeff_C_mul_X_pow,he12,he] at h12 h7
  norm_num [add_mul,mul_assoc,coeff_add,coeff_C_mul,coeff_X_pow_mul',h9] at h12 h7
  have hz : (36:F)*u^5 = 0 := by
    rw [← h12] at h7
    have ht : (36:F)*u^5 = -( -(16*u^5) - u*(20*u^4)) := by ring
    rw [ht,sub_eq_zero.mpr h7,neg_zero]
  by_contra hn
  exact mul_ne_zero h36 (pow_ne_zero _ hn) hz

lemma collision_pure [CharP F 19] (a b : F)
    (h : Six ((X+C 0)^9*(X-C 0)^19*X^4 +
      (C (b*3985034625)*X^19 + C (a*82225)*X^27)) S B L E) : a = 0 := by
  have h2 : (2:F) ≠ 0 := by
    have := (CharP.cast_eq_zero_iff F 19 2).not.mpr (by decide)
    exact_mod_cast this
  have h36 : (36:F) ≠ 0 := by
    have := (CharP.cast_eq_zero_iff F 19 36).not.mpr (by decide)
    exact_mod_cast this
  have h12 : (82225:F) = 12 := by
    exact_mod_cast CharP.natCast_eq_natCast' F 19 (a:=82225) (b:=12) (by decide)
  have h3 : (3:F) ≠ 0 := by
    have := (CharP.cast_eq_zero_iff F 19 3).not.mpr (by decide)
    exact_mod_cast this
  let v := b*3985034625/2
  have hv : 2*v = b*3985034625 := by
    dsimp [v]
    rw [mul_div_cancel₀ _ h2]
  have hx : 3*a = 0 := by
    apply sparse _ v h2 h36 (S:=S) (B:=B) (L:=L) (E:=E)
    rw [hv,show (4:F)*(3*a) = a*82225 by rw [h12]; ring]
    rw [map_zero,add_zero,sub_zero,← pow_add,← pow_add] at h
    rw [show 9+19+4 = (32:ℕ) by decide,add_comm (C _*X^19),← add_assoc] at h
    exact h
  exact (mul_eq_zero.mp hx).resolve_left h3

/-- Collision with the pure quartic leaves only the 19th-power perturbation. -/
theorem refined_residue (hc : Candidate 9 19) :
    ∃ (V : ValuationSubring K), CharP (IsLocalRing.ResidueField V) 19 ∧
    ∃ (z a b : IsLocalRing.ResidueField V) (m s r l e : (IsLocalRing.ResidueField V)[X]),
      m.Monic ∧ m.natDegree = 4 ∧ (z = 0 ∨ a = 0) ∧
      (z = 0 → m = X^4 → a = 0 ∧ b ≠ 0) ∧
      Six ((X+C z)^9*(X-C z)^19*m +
        (C (b*3985034625)*X^19 + C (a*82225)*X^27)) s r l e := by
  obtain ⟨V,hp,z,a,b,m,s,r,l,e,hm,hd,ha,hn,h⟩ := residue_system hc
  refine ⟨V,hp,z,a,b,m,s,r,l,e,hm,hd,ha,?_,h⟩
  let _ : CharP (IsLocalRing.ResidueField V) 19 := hp
  intro hz he
  subst z
  subst m
  have hh := collision_pure a b h
  exact ⟨hh,((hn.resolve_left (not_not.mpr rfl)).resolve_left (not_not.mpr hh)).resolve_right
    (not_not.mpr rfl)⟩

end MF01.Hermite19
