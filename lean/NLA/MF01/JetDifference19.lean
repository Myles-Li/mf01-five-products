import NLA.MF01.OrdinaryLift
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.RingTheory.LocalRing.ResidueField.Basic

/-! A finite first-order comparison. If two tuples agree in the residue
field and their function values agree modulo an ideal, an invertible
residual Jacobian forces the tuples to agree modulo that very ideal.
No complete or discrete valuation is needed. -/

open IsLocalRing
namespace MF01.JetDifference

variable {R : Type*} [CommRing R] [IsLocalRing R]
local notation "π" => residue R

def First (d x y : R) (c : ResidueField R) : Prop := ∃ u, x-y=d*u ∧ π u=c

namespace First

variable {d x x' y y' : R} {a b : ResidueField R}

lemma const (d x : R) : First d x x 0 := ⟨0,by simp,map_zero _⟩

lemma same (h : First d x y a) (hd : π d=0) : π x=π y := by
  obtain ⟨u,hu,_⟩ := h
  apply sub_eq_zero.mp
  rw [← map_sub,hu,map_mul,hd,zero_mul]

lemma add (h : First d x x' a) (g : First d y y' b) :
    First d (x+y) (x'+y') (a+b) := by
  obtain ⟨u,hu,rfl⟩ := h
  obtain ⟨v,hv,rfl⟩ := g
  exact ⟨u+v,by rw [mul_add,← hu,← hv];ring,map_add _ _ _⟩

lemma sub (h : First d x x' a) (g : First d y y' b) :
    First d (x-y) (x'-y') (a-b) := by
  obtain ⟨u,hu,rfl⟩ := h
  obtain ⟨v,hv,rfl⟩ := g
  exact ⟨u-v,by rw [mul_sub,← hu,← hv];ring,map_sub _ _ _⟩

lemma mul (h : First d x x' a) (g : First d y y' b) (hd : π d=0) :
    First d (x*y) (x'*y') (a*π y'+π x'*b) := by
  rw [← h.same hd]
  obtain ⟨u,hu,rfl⟩ := h
  obtain ⟨v,hv,rfl⟩ := g
  exact ⟨u*y'+x*v,by rw [mul_add,← mul_assoc,← hu,mul_left_comm d,← hv];ring,
    by rw [map_add,map_mul,map_mul]⟩

lemma smul (h : First d x x' a) (r : R) :
    First d (r*x) (r*x') (π r*a) := by
  obtain ⟨u,hu,rfl⟩ := h
  exact ⟨r*u,by rw [mul_left_comm d,← hu,mul_sub],map_mul _ _ _⟩

lemma half (u : IsUnit (2:R)) (h : First d (2*x) (2*x') (2*a)) :
    First d x x' a := by
  obtain ⟨v,hv⟩ := u.exists_right_inv
  have he := h.smul v
  rw [← mul_assoc,← mul_assoc,← mul_assoc,mul_comm v,hv,one_mul,one_mul,
    mul_comm (π v),← map_ofNat π 2,← map_mul,hv,map_one,one_mul] at he
  exact he

lemma sum {ι : Type*} {s : Finset ι} {f g : ι → R} {v : ι → ResidueField R}
    (h : ∀ i ∈ s, First d (f i) (g i) (v i)) :
    First d (∑ i ∈ s, f i) (∑ i ∈ s, g i) (∑ i ∈ s, v i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const d 0
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi,Finset.sum_insert hi]
    exact (h i (by simp)).add (ih (fun j hj => h j (by simp [hj])))

lemma zero_mod {I : Ideal R} (h : First d x x' a) (hd : d ∉ I) (he : x-x' ∈ I) :
    a=0 := by
  obtain ⟨u,hu,rfl⟩ := h
  by_contra hn
  obtain ⟨v,hv⟩ := ((residue_ne_zero_iff_isUnit u).mp hn).exists_right_inv
  apply hd
  simpa only [hu,mul_assoc,hv,mul_one] using I.mul_mem_right v he

lemma unique [IsDomain R] (hd : d≠0) (h : First d x y a) (g : First d x y b) :
    a=b := by
  obtain ⟨u,hu,rfl⟩ := h
  obtain ⟨v,hv,rfl⟩ := g
  rw [mul_left_cancel₀ hd (hu.symm.trans hv)]

end First

variable [PreValuationRing R] [NoZeroDivisors R]
variable {ι κ : Type*} [Fintype ι]

/-- A nonzero difference direction, normalized so that one coordinate
is exactly 1 and the divisor belongs to the maximal ideal. -/
lemma direction (I : Ideal R) {x y : ι → R} (he : ∀ i, π (x i)=π (y i))
    (hn : ∃ i, x i-y i ∉ I) :
    ∃ (d : R) (v : ι → ResidueField R), d∉I ∧ d≠0 ∧ π d=0 ∧ (∃ i, v i=1) ∧
      ∀ i, First d (x i) (y i) (v i) := by
  classical
  obtain ⟨i,hi⟩ := hn
  let f (j : ι) := x j-y j
  let L := Finset.univ.toList.map f
  have hm (j : ι) : f j ∈ L := List.mem_map_of_mem (by simp)
  obtain ⟨d,hd,hdiv⟩ := Truncated19.choose_common L (by
    intro hh
    have := hm i
    rw [hh] at this
    simp at this)
  obtain ⟨j,_,hj⟩ := List.mem_map.mp hd
  have hn : d∉I := by
    intro hI
    obtain ⟨u,hu⟩ := hdiv _ (hm i)
    exact hi (show f i ∈ I by rw [hu];exact I.mul_mem_right _ hI)
  have nd : d≠0 := fun h => hn (h.symm ▸ I.zero_mem)
  have rd : π d=0 := by rw [← hj,show f j = _ from rfl,map_sub,he,sub_self]
  choose q hq using fun j => hdiv _ (hm j)
  refine ⟨d,fun j => π (q j),hn,nd,rd,⟨j,?_⟩,fun j => ⟨q j,hq j,rfl⟩⟩
  have hh : q j=1 := mul_left_cancel₀ nd ((hq j).symm.trans (hj.trans (mul_one d).symm))
  change π (q j)=1
  rw [hh,map_one]

/-- Only injectivity on first-order directions is needed. The target
    family of functions need not have the same size as the source. -/
theorem compare (I : Ideal R) {x y : ι → R} {p q : κ → R}
    (he : ∀ i, π (x i)=π (y i)) (hI : ∀ i, p i-q i ∈ I)
    (hlin : ∀ (d : R) (v : ι → ResidueField R), d≠0 → π d=0 →
      (∀ i, First d (x i) (y i) (v i)) →
      ∃ w : κ → ResidueField R, (∀ i, First d (p i) (q i) (w i)) ∧ (w=0 → v=0)) :
    ∀ i, x i-y i ∈ I := by
  by_contra! hn
  obtain ⟨d,v,h,nd,rd,⟨j,hj⟩,hd⟩ := direction I he hn
  obtain ⟨w,hw,hv⟩ := hlin d v nd rd hd
  have hz : w=0 := funext fun i => (hw i).zero_mod h (hI i)
  rw [hv hz] at hj
  exact zero_ne_one hj

/-- Residual Jacobian criterion in a square chart, valid for every
    finite dimension (including the three-coordinate case). -/
theorem jacobian [DecidableEq ι] (I : Ideal R) {x y p q : ι → R}
    (he : ∀ i, π (x i)=π (y i)) (hI : ∀ i, p i-q i ∈ I)
    (J : Matrix ι ι (ResidueField R)) (hJ : J.det≠0)
    (hlin : ∀ (d : R) (v : ι → ResidueField R), d≠0 → π d=0 →
      (∀ i, First d (x i) (y i) (v i)) →
      ∀ i, First d (p i) (q i) (J.mulVec v i)) :
    ∀ i, x i-y i ∈ I := by
  apply compare I he hI
  intro d v nd rd hd
  refine ⟨J.mulVec v,hlin d v nd rd hd,fun h => ?_⟩
  have ht := congrArg (Matrix.mulVec J⁻¹) h
  rwa [Matrix.mulVec_mulVec,Matrix.nonsing_inv_mul J (isUnit_iff_ne_zero.mpr hJ),
    Matrix.one_mulVec,Matrix.mulVec_zero] at ht

end MF01.JetDifference
