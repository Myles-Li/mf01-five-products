import NLA.MF01.Six

/-! The three last-gate equations share *one* projective parameter.
For a real program take (u,v)=(2w,1). Reduction may send either
coordinate to zero. The test uses no division by their values. -/
open Polynomial

namespace MF01
variable {R T : Type*} [CommRing R] [CommRing T]

structure LowPart (B A : R[X]) : Prop where
  deg : A.natDegree ≤ 4
  skew : 2*A.coeff 3 = B.coeff 7 * A.coeff 4

noncomputable def lastForm (S B L E : R[X]) (u v : R) :=
  C (u^2)*(B^2-S) - C (2*u*v)*E + C (v^2)*L^2

noncomputable def rem8 (B F : R[X]) := F-C (F.coeff 8)*B

def LastRoot (S B L E : R[X]) (u v : R) : Prop :=
  LowPart B (rem8 B (lastForm S B L E u v))

structure FullRows (P S B L E : R[X]) : Prop extends Six P S B L E where
  root : ∃ u v : R, (u≠0 ∨ v≠0) ∧ LastRoot S B L E u v

variable {A D P S B L E : R[X]} {u v : R}

lemma Rows.full {P S B L E : ℝ[X]} {w : ℝ} (h : Rows P S B L E w) :
    FullRows P S B L E := by
  refine ⟨h.six,2*w,1,.inr one_ne_zero,?_⟩
  have he : lastForm S B L E (2*w) 1 =
      C (4*w^2)*(B^2-S)-C (4*w)*E+L^2 := by
    rw [lastForm,show (2*w)^2=4*w^2 by ring,show 2*(2*w)*1=4*w by ring,
      one_pow,map_one,one_mul]
  rw [LastRoot,he,rem8]
  refine ⟨h.common.2.1,?_⟩
  rw [h.common.2.2]
  ring

lemma LowPart.add (h : LowPart B A) (g : LowPart B D) : LowPart B (A+D) := by
  refine ⟨natDegree_add_le_of_degree_le h.deg g.deg,?_⟩
  rw [coeff_add,coeff_add,mul_add,h.skew,g.skew,mul_add]

lemma LowPart.scale (h : LowPart B A) (t : R) : LowPart B (C t*A) := by
  refine ⟨(natDegree_C_mul_le _ _).trans h.deg,?_⟩
  rw [coeff_C_mul,coeff_C_mul,mul_left_comm,h.skew,mul_left_comm]

lemma LowPart.const (B : R[X]) (t : R) : LowPart B (C t) := by
  refine ⟨by rw [natDegree_C];decide,?_⟩
  simp

lemma LowPart.project (h : LowPart B A) (hb : B.coeff 8=1) (t : R) :
    LowPart B (rem8 B (A+C t*B)) := by
  rw [rem8,coeff_add,coeff_C_mul,hb,mul_one,
    coeff_eq_zero_of_natDegree_lt (h.deg.trans_lt (by decide : 4<8)),
    zero_add,add_sub_cancel_right]
  exact h

lemma LowPart.map (h : LowPart B A) (φ : R →+* T) : LowPart (B.map φ) (A.map φ) := by
  refine ⟨natDegree_map_le.trans h.deg,?_⟩
  have he := congrArg φ h.skew
  rw [map_mul,map_mul,map_ofNat] at he
  rw [coeff_map,coeff_map,coeff_map,he]

lemma LowPart.reflect_map (φ : R →+* T) (hi : Function.Injective φ)
    (h : LowPart (B.map φ) (A.map φ)) : LowPart B A := by
  refine ⟨by simpa only [natDegree_map_eq_of_injective hi] using h.deg,hi ?_⟩
  rw [map_mul,map_mul,map_ofNat,← coeff_map,← coeff_map,← coeff_map,h.skew]

lemma map_last (φ : R →+* T) (S B L E : R[X]) (u v : R) :
    (rem8 B (lastForm S B L E u v)).map φ =
      rem8 (B.map φ) (lastForm (S.map φ) (B.map φ) (L.map φ) (E.map φ) (φ u) (φ v)) := by
  have he : (lastForm S B L E u v).map φ =
      lastForm (S.map φ) (B.map φ) (L.map φ) (E.map φ) (φ u) (φ v) := by
    simp only [lastForm,Polynomial.map_add,Polynomial.map_sub,Polynomial.map_mul,
      Polynomial.map_C,Polynomial.map_pow]
    simp only [map_mul,map_ofNat,map_pow]
  rw [rem8,rem8,Polynomial.map_sub,Polynomial.map_mul,Polynomial.map_C,← coeff_map,he]

lemma LastRoot.map (h : LastRoot S B L E u v) (φ : R →+* T) :
    LastRoot (S.map φ) (B.map φ) (L.map φ) (E.map φ) (φ u) (φ v) := by
  rw [LastRoot,← map_last]
  exact LowPart.map h φ

lemma LastRoot.reflect_map (φ : R →+* T) (hi : Function.Injective φ)
    (h : LastRoot (S.map φ) (B.map φ) (L.map φ) (E.map φ) (φ u) (φ v)) :
    LastRoot S B L E u v := by
  unfold LastRoot at h
  rw [← map_last] at h
  exact LowPart.reflect_map φ hi h

lemma LastRoot.scale (h : LastRoot S B L E u v) (t : R) :
    LastRoot S B L E (t*u) (t*v) := by
  have he : lastForm S B L E (t*u) (t*v) = C (t^2)*lastForm S B L E u v := by
    simp only [lastForm,map_mul,map_pow,map_ofNat]
    ring
  rw [LastRoot,rem8,he,coeff_C_mul,map_mul,mul_assoc,← mul_sub]
  exact LowPart.scale h _

lemma FullRows.map (h : FullRows P S B L E) (φ : R →+* T) (hi : Function.Injective φ) :
    FullRows (P.map φ) (S.map φ) (B.map φ) (L.map φ) (E.map φ) := by
  obtain ⟨u,v,hn,hr⟩ := h.root
  refine ⟨h.toSix.map φ,φ u,φ v,?_,hr.map φ⟩
  simpa only [Ne,map_eq_zero_iff φ hi] using hn

end MF01
