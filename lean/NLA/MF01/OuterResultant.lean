import NLA.MF01.OuterRoots
import NLA.MF01.ContactConic

/-! Normalize the three paired resultants in the domain first.
Neither the ratios nor the projections are divided in the quotient. -/
open Polynomial
namespace MF01.LastGate.ContactLift.Outer
open Quarter
variable {R T : Type*} [CommRing R] [CommRing T]
variable {B J A L E : R[X]}

lemma map_wedge (φ : R →+* T) (i j : Row) :
    φ (wedge B J E i j)=wedge (B.map φ) (J.map φ) (E.map φ) i j := by
  simp only [wedge,map_sub,map_mul,project_map]

lemma scale_tail (h : TailSpace B L E) (x : R) : TailSpace B (C x*L) (C x*E) := by
  refine ⟨(natDegree_C_mul_le _ _).trans h.degL,by rw [coeff_C_mul,h.zeroL,mul_zero],?_,
    (natDegree_C_mul_le _ _).trans h.degE,?_⟩
  · rw [coeff_C_mul,coeff_C_mul,mul_left_comm,h.skewL,mul_left_comm x]
  rw [coeff_C_mul,coeff_C_mul,h.skewE,mul_left_comm x]

lemma scale_pair (h : ∀ i j, wedge B J E i j*wedge B E (L^2) i j=0)
    (x y : R) (i j : Row) :
    wedge B (C x*J) (C y*E) i j*wedge B (C y*E) ((C y*L)^2) i j=0 := by
  have h' := h i j
  rw [mul_pow,← map_pow]
  simp only [wedge,project_scale] at h' ⊢
  linear_combination x*y^4*h'

variable [IsDomain R] {P S L' E' : R[X]} {d b : R}

lemma divide_rows (h : FullRows P S B L' E') (hd : d≠0) (hb : b≠0)
    (hJ : B^2-S=C b*J) (hL : L'=C d*L) (hE : E'=C d*E) (i j : Row) :
    b*wedge B J (L^2) i j^2=4*(wedge B J E i j*wedge B E (L^2) i j) := by
  have he := (necessary h).2 i j
  simp only [resultant2,rows,hJ,hL,hE,mul_pow (C d) L,← map_pow C d 2,project_scale] at he
  apply mul_left_cancel₀ (mul_ne_zero hb (pow_ne_zero 4 hd))
  unfold wedge
  linear_combination he

lemma pair_map [CharP T 13] (φ : R →+* T)
    (h : FullRows P S B L' E') (hd : d≠0) (hb : b≠0) (hz : φ b=0)
    (hJ : B^2-S=C b*J) (hL : L'=C d*L) (hE : E'=C d*E) (i j : Row) :
    wedge (B.map φ) (J.map φ) (E.map φ) i j*
      wedge (B.map φ) (E.map φ) ((L.map φ)^2) i j=0 := by
  have he := congrArg φ (divide_rows h hd hb hJ hL hE i j)
  simp only [map_mul,hz,zero_mul,map_wedge,Polynomial.map_pow,map_ofNat] at he
  have hi : (10:T)*4=1 := by linear_combination 3*(thirteen (R:=T))
  rw [← one_mul (_*_ : T),← hi,mul_assoc,← he,mul_zero]

theorem last_pair [CharP T 13] (φ : R →+* T)
    (h : FullRows P S B L' E') (hd : d≠0) (hb : b≠0) (hz : φ b=0)
    (hJ : B^2-S=C b*J) (hA : S^2-P=C d*A) (x y : T) :
    ∃ M N : T[X], C y*A.map φ=B.map φ*M+N ∧ TailSpace (B.map φ) M N ∧
      ∀ i j, wedge (B.map φ) (C x*J.map φ) N i j*wedge (B.map φ) N (M^2) i j=0 := by
  obtain ⟨⟨L,hL⟩,⟨E,hE⟩⟩ := h.toSix.tail_divisible (show C d∣S^2-P from ⟨A,hA⟩)
  have ht : TailSpace B L' E' := ⟨h.degL,h.zeroL,h.skewL,h.degE,h.skewE⟩
  rw [hL,hE] at ht
  have he : A=B*L+E := by
    apply mul_left_cancel₀ (C_ne_zero.mpr hd)
    rw [← hA,h.quotient,hL,hE];ring
  refine ⟨_,_,?_,scale_tail ((ht.cancel hd).map φ) y,
    scale_pair (pair_map φ h hd hb hz hJ hL hE) x y⟩
  rw [he,Polynomial.map_add,Polynomial.map_mul]
  ring

end MF01.LastGate.ContactLift.Outer
