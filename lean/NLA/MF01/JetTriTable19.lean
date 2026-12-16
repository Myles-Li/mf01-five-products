import NLA.MF01.JetTri19

/-! Verification of a cubic-coefficient local table. The dimensions
    and residual equations are the same as in JetTable19. -/
open Polynomial
namespace MF01.JetRadix.Tri
open Expr Hermite19.Jets.Cubic

structure System where
  base : Seq
  extra : Seq
  d : ℤ
  m : Tri Seq
  s : Tri Seq
  b : Tri Seq
  l : Tri Seq
  r19 : Tri Seq
  r21 : Tri Seq
  r25 : Tri Seq

variable {R : Type*} [CommRing R] (z a b v : R)
variable {d : ℕ}

lemma take_coeff (p : Tri Seq) (i : ℕ) :
    total z a b v d (take i p)=C ((total z a b v d p).coeff i) := by
  simp only [total,value,take,lift,sum_cut,coeff_add,coeff_C_mul,
    ← map_pow, map_add,map_mul]

def fast3 {n : ℕ} (rad l : ℕ) (p q : Tri (Expr n)) :=
  fast rad l p.c q.c && fast rad l p.x q.x && fast rad l p.y q.y

lemma aggregate (rad l : ℕ) (f g : (i : ℕ) → Tri (Expr i))
    (h : ∀ j : Fin (d+1), fast3 rad l (f j.val) (g j.val)=true)
    (i : ℕ) (hi : i<l) :
    (finish z a b v d f).coeff i = (finish z a b v d g).coeff i := by
  simp only [fast3,fast_eq,Bool.and_eq_true] at h
  rw [finish,finish,finsetSum_coeff,finsetSum_coeff]
  apply Finset.sum_congr rfl
  intro n hn
  have he := h ⟨n,Finset.mem_range.mp hn⟩
  have hc := sound z a b he.1.1 i hi
  have hx := sound z a b he.1.2 i hi
  have hy := sound z a b he.2 i hi
  change (atPoint z a b (f n).c).coeff i=(atPoint z a b (g n).c).coeff i at hc
  change (atPoint z a b (f n).x).coeff i=(atPoint z a b (g n).x).coeff i at hx
  change (atPoint z a b (f n).y).coeff i=(atPoint z a b (g n).y).coeff i at hy
  simp only [point,value,lift,coeff_add,← map_pow,coeff_C_mul,hc,hx,hy]

namespace System
variable (p : System)

def rhs (n : ℕ) :=
  join (multiple 0 p.d
    (join (part1 p.base p.m n) (multiple 0 p.d (pure (Axial.atDeg p.extra n)))))
    (join (multiple 19 p.d (atN p.r19 n)) (multiple 20 1 (cross p.b p.l n)))

def skew (n : ℕ) :=
  join (cross (take 1 p.b) (take 0 p.l) n) (multiple 0 (2*p.d) (atN p.r21 n))

def mainRow (rad n : ℕ) := fast3 rad 26 (cross p.s p.s n) (p.rhs n)
def rest (rad n : ℕ) :=
  fast3 rad 10 (cross p.b p.b n) (multiple 0 p.d (atN p.s n)) &&
  fast3 rad 1 (multiple 0 (2*p.d) (atN (take 1 p.l) n)) (p.skew n) &&
  fast3 rad 1 (atN (take 5 p.l) n) (atN p.r25 n)

def normalized (d degree idx : ℕ) (x : Seq) (c : ℤ) : Prop :=
  (x.all fun l => l.all fun t => t.1.t≤degree)=true ∧
    ∀ i : Fin (d+1), cut idx (x.getD i.val [])=
      if i.val=0 ∧ c≠0 then [(⟨0,0,0,0⟩,c)] else []

def norm (d degree idx : ℕ) (x : Tri Seq) (c : ℤ) :=
    normalized d degree idx x.c c ∧ normalized d degree idx x.x 0 ∧ normalized d degree idx x.y 0

def support (strict : Bool) (d : ℕ) : Prop :=
    valid strict d p.base ∧ valid3 strict d p.m ∧ valid3 strict d p.s ∧
    valid3 strict d p.b ∧ valid3 strict d p.l ∧ valid3 strict d (take 1 p.b) ∧
    valid3 strict d (take 0 p.l) ∧ norm d 16 0 p.s p.d ∧ norm d 8 0 p.b p.d

lemma scalar_norm {x : Seq} {c : ℤ} {n j : ℕ} (h : normalized d n j x c) :
    (sum z a b d x).natDegree≤n ∧ (sum z a b d x).coeff j=c := by
  obtain ⟨hd,hc⟩ := h
  constructor
  · apply natDegree_sum_le_of_forall_le
    intro i _
    simp only [List.all_eq_true,decide_eq_true_eq] at hd
    have he : ∀ t ∈ x.getD i [], t.1.t≤n := by
      intro t ht
      apply hd _ _ t ht
      by_cases hi : i<x.length
      · simp only [List.getD,List.getElem?_eq_getElem hi,Option.getD_some]
        exact List.getElem_mem hi
      simp [List.getD,List.getElem?_eq_none (not_lt.mp hi)] at ht
    unfold JetRadix.apply
    generalize x.getD i []=l at *
    induction l with
    | nil => simp [JetRadix.eval]
    | cons t ts ih =>
      rw [JetRadix.eval]
      exact natDegree_add_le_of_degree_le ((natDegree_monomial_le _).trans (he t (by simp)))
        (ih (fun v hv => he v (by simp [hv])))
  rw [JetRadix.sum,finsetSum_coeff,Finset.sum_eq_single_of_mem 0
    (show 0 ∈ Finset.range (d+1) by simp)]
  · have ht := hc ⟨0,by omega⟩
    have hu := eval_cut z a b (x.getD 0 []) j
    change cut j (x.getD 0 [])=if (0:ℕ)=0 ∧ c≠0 then _ else _ at ht
    rw [ht] at hu
    apply C_injective
    rw [apply,← hu]
    by_cases he : c=0
    · simp [he,JetRadix.eval]
    simp [he,JetRadix.eval,val]
  intro i hi ne
  have ht := hc ⟨i,Finset.mem_range.mp hi⟩
  have hu := eval_cut z a b (x.getD i []) j
  change cut j (x.getD i [])=if i=0 ∧ c≠0 then _ else _ at ht
  rw [ht,if_neg (fun e => ne e.1)] at hu
  apply C_injective
  rw [apply,← hu,JetRadix.eval,map_zero]

lemma total_norm {x : Tri Seq} {c : ℤ} {n j : ℕ} (h : norm d n j x c) :
    (total z a b v d x).natDegree≤n ∧ (total z a b v d x).coeff j=c := by
  obtain ⟨d1,h1⟩ := scalar_norm z a b h.1
  obtain ⟨d2,h2⟩ := scalar_norm z a b h.2.1
  obtain ⟨d3,h3⟩ := scalar_norm z a b h.2.2
  simp only [total,value,lift,← map_pow]
  refine ⟨natDegree_add_le_of_degree_le
    (natDegree_add_le_of_degree_le d1 ((natDegree_C_mul_le _ _).trans d2))
      ((natDegree_C_mul_le _ _).trans d3),?_⟩
  rw [coeff_add,coeff_add,coeff_C_mul,coeff_C_mul,h1,h2,h3,Int.cast_zero,mul_zero,mul_zero,
    add_zero,add_zero]

end System
end MF01.JetRadix.Tri
