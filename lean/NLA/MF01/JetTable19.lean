import NLA.MF01.JetSum19
import NLA.MF01.JetRows19

/-! Soundness of the complete local table. Both kinds of missing
    coefficient (17 or 19) use the same theorem. -/

open Polynomial
namespace MF01.JetRadix
open Expr Axial

structure System where
  base : Seq
  extra : Seq
  index : ℕ
  data : Tables

namespace System
variable (p : System)

def rhs (n : ℕ) :=
  add (scale 0 p.data.d
      (add (part p.base p.data.m n) (scale 0 p.data.d (atDeg p.extra n))))
    (add (scale p.index p.data.d (atDeg p.data.r17 n))
      (scale 20 1 (part p.data.b p.data.l n)))

def testAt (rad n : ℕ) :=
  test rad 26 (part p.data.s p.data.s n) (p.rhs n) &&
  test rad 10 (part p.data.b p.data.b n) (scale 0 p.data.d (atDeg p.data.s n)) &&
  test rad 1 (scale 0 (2*p.data.d) (atDeg (coeffs 1 p.data.l) n)) (skew p.data n) &&
  test rad 1 (atDeg (coeffs 5 p.data.l) n) (atDeg p.data.r25 n)

def normal (d degree : ℕ) (f : Seq) : Prop :=
  (f.all fun l => l.all fun t => t.1.t ≤ degree)=true ∧
    ∀ i : Fin (d+1), cut 0 (f.getD i.val []) =
      if i.val=0 then [(⟨0,0,0,0⟩,p.data.d)] else []

def support (strict : Bool) (d : ℕ) : Prop :=
  valid strict d p.base ∧ valid strict d p.data.m ∧ valid strict d p.data.s ∧
  valid strict d p.data.b ∧ valid strict d p.data.l ∧
  valid strict d (coeffs 1 p.data.b) ∧ valid strict d (coeffs 0 p.data.l) ∧
  p.normal d 16 p.data.s ∧ p.normal d 8 p.data.b

variable {R : Type*} [CommRing R] (z a b : R) {strict : Bool} {d : ℕ}

lemma normal_eval {f : Seq} {degree : ℕ} (h : p.normal d degree f) :
    (sum z a b d f).coeff 0=p.data.d ∧ (sum z a b d f).natDegree ≤ degree := by
  obtain ⟨hh,hc⟩ := h
  constructor
  · rw [JetRadix.sum,finsetSum_coeff,Finset.sum_eq_single_of_mem 0
      (show 0 ∈ Finset.range (d+1) by simp)]
    · have ht := hc ⟨0,by omega⟩
      have hu := eval_cut z a b (f.getD 0 []) 0
      change cut 0 (f.getD 0 [])=_ at ht
      rw [ht,if_pos rfl] at hu
      apply C_injective
      rw [apply,← hu]
      simp [JetRadix.eval,val]
    · intro i hi ne
      have ht := hc ⟨i,Finset.mem_range.mp hi⟩
      have hu := eval_cut z a b (f.getD i []) 0
      change cut 0 (f.getD i [])=if i=0 then _ else _ at ht
      rw [ht,if_neg ne] at hu
      apply C_injective
      rw [apply,← hu,JetRadix.eval,map_zero]
  unfold JetRadix.sum
  apply natDegree_sum_le_of_forall_le
  intro i _
  simp only [List.all_eq_true,decide_eq_true_eq] at hh
  have he : ∀ t ∈ f.getD i [], t.1.t ≤ degree := by
    intro t ht
    apply hh _ _ t ht
    by_cases hi : i<f.length
    · simp only [List.getD,List.getElem?_eq_getElem hi,Option.getD_some]
      exact List.getElem_mem hi
    simp [List.getD,List.getElem?_eq_none (not_lt.mp hi)] at ht
  unfold apply
  generalize f.getD i []=l at *
  induction l with
  | nil => simp [JetRadix.eval]
  | cons t ts ih =>
    rw [JetRadix.eval]
    exact natDegree_add_le_of_degree_le ((natDegree_monomial_le _).trans (he t (by simp)))
      (ih (fun v hv => he v (by simp [hv])))

lemma val_at (f : Seq) (n : ℕ) :
    atPoint z a b (atDeg f n)=apply z a b f n := rfl

theorem rows {rad : ℕ} (hk : Kills z a b strict d) (hs : p.support strict d)
    (h : ∀ i : Fin (d+1), p.testAt rad i.val=true) :
    Rows (p.data.d:R)
      (sum z a b d p.base*sum z a b d p.data.m+sum z a b d p.extra*C (p.data.d:R))
      (sum z a b d p.data.s) (sum z a b d p.data.b) (sum z a b d p.data.l)
      (sum z a b d p.data.r17*X^p.index)
      ((sum z a b d p.data.r21).coeff 0) ((sum z a b d p.data.r25).coeff 0) := by
  obtain ⟨h0,hm,hs,hb,hl,hb1,hl0,hss,hbb⟩ := hs
  obtain ⟨hs',hds⟩ := p.normal_eval z a b hss
  obtain ⟨hb',hdb⟩ := p.normal_eval z a b hbb
  simp only [testAt,Bool.and_eq_true] at h
  refine ⟨hs',hb',hds,hdb,?_,?_,?_,?_⟩
  · intro i hi
    rw [sq,sum_prod hk hs hs,sum_prod hk h0 hm,sum_prod hk hb hl]
    unfold JetRadix.sum
    simp only [Finset.sum_mul,← Finset.sum_add_distrib,finsetSum_coeff]
    apply Finset.sum_congr rfl
    intro n hn
    have he := sound z a b (h ⟨n,Finset.mem_range.mp hn⟩).1.1.1 i hi
    simp only [rhs,atPoint,eval_scale,val_at,Int.cast_one,map_one,one_mul,pow_zero,mul_one] at he
    rw [he]
    congr 1
    ring
  · intro i hi
    rw [sq,sum_prod hk hb hb]
    simp only [JetRadix.sum,Finset.sum_mul,finsetSum_coeff]
    apply Finset.sum_congr rfl
    intro n hn
    have he := sound z a b (h ⟨n,Finset.mem_range.mp hn⟩).1.1.2 i hi
    simpa only [eval_scale,val_at,pow_zero,mul_one] using he
  · have ht := sum_prod hk hb1 hl0
    rw [sum_cut,sum_cut,← map_mul] at ht
    have hh := congrArg (fun p : R[X] => p.coeff 0) ht
    simp only [coeff_C_zero,finsetSum_coeff] at hh
    rw [hh]
    simp only [JetRadix.sum,finsetSum_coeff,Finset.sum_mul,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro n hn
    have he := sound z a b (h ⟨n,Finset.mem_range.mp hn⟩).1.2 0 (by decide)
    rw [skew,atPoint,eval_scale,val_at,apply_coeffs,eval_scale,val_at,pow_zero,mul_one] at he
    simpa only [← map_mul C,coeff_C_zero,coeff_add,coeff_mul_C,Int.cast_mul,Int.cast_ofNat] using he
  · simp only [JetRadix.sum,finsetSum_coeff]
    apply Finset.sum_congr rfl
    intro n hn
    have he := sound z a b (h ⟨n,Finset.mem_range.mp hn⟩).2 0 (by decide)
    rwa [val_at,val_at,apply_coeffs,coeff_C_zero] at he

end System
end MF01.JetRadix
