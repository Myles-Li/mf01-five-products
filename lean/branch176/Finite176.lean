import Matrix176

/-! Why a finite coefficient sweep suffices. The numerical arrays and
their equality checks are still obligations. All indices start at zero. -/
namespace MF01.Fibre.Matrix176
open Polynomial Uni
set_option maxHeartbeats 1500000

lemma degDigits (k n : ℕ) : (digits k n).natDegree ≤ k := by
  induction k generalizing n with
  | zero => rw [digits,natDegree_zero]
  | succ k ih =>
    rw [digits]
    apply natDegree_add_le_of_degree_le
    · rw [natDegree_natCast]; exact Nat.zero_le _
    · apply natDegree_mul_le.trans
      rw [add_comm]
      exact Nat.add_le_add (ih _) natDegree_X_le

lemma degShort (l : List ℕ) : (short l).natDegree ≤ l.length := by
  induction l with
  | nil => rw [short,natDegree_zero]; exact le_rfl
  | cons a l ih =>
    rw [short,List.length_cons]
    apply natDegree_add_le_of_degree_le
    · rw [natDegree_natCast]; exact Nat.zero_le _
    · apply natDegree_mul_le.trans
      rw [add_comm]
      exact Nat.add_le_add ih natDegree_X_le

/-- The polynomial entries of v stop at index 31151. The comparison
continues to 31188, including all 37 possible tail coefficients. -/
def Sweep (M : Mat) (w : Row) :=
  ∃ v : Fin 2098 → R, (∀ i, (v i).natDegree ≤ 31151) ∧
    ∀ (j : Fin 2342) (k : ℕ), k ≤ 31188 →
      (w j).coeff k = ∑ i, ∑ a ∈ Finset.antidiagonal k,
        (v i).coeff a.1 * (M i j).coeff a.2

lemma Sweep.sound {M : Mat} {w : Row} (s : Sweep M w)
    (hm : ∀ i j, (M i j).natDegree ≤ 37) (hw : ∀ j, (w j).natDegree ≤ 31188) :
    InSpan M w := by
  obtain ⟨v,hv,he⟩ := s
  refine ⟨v,fun j => ?_⟩
  have hd : (∑ i, v i*M i j).natDegree ≤ 31188 :=
    natDegree_sum_le_of_forall_le _ _ (fun i _ =>
      natDegree_mul_le.trans (Nat.add_le_add (hv i) (hm i j)))
  ext k
  by_cases hk : k ≤ 31188
  · rw [finsetSum_coeff]
    simp only [coeff_mul]
    exact he j k hk
  · rw [coeff_eq_zero_of_natDegree_lt ((hw j).trans_lt (lt_of_not_ge hk)),
        coeff_eq_zero_of_natDegree_lt (hd.trans_lt (lt_of_not_ge hk))]

structure Checks (q : Presentation) : Prop where
  hm : ∀ i j, (q.M i j).natDegree ≤ 37
  hb : ∀ i j, (q.b i j).natDegree ≤ 14
  base : Sweep q.M (fun j => long baseRow*q.b 0 j)
  z : Sweep q.M (W q 1 H0 right0)
  c : Sweep q.M (W q 2 H1 right1)
  d : Sweep q.M (W q 3 H2 right2)
  e : Sweep q.M (W q 4 H3 right3)
  g : Sweep q.M (W q 5 H4 right4)

theorem Checks.certified {q : Presentation} (h : Checks q) : Certified q := by
  have one (j : Fin 2342) (n : ℕ) :
      (long n*q.b 0 j).natDegree ≤ 31188 := by
    rw [long,width.property]
    exact natDegree_mul_le.trans ((Nat.add_le_add (degDigits 20000 n) (h.hb 0 j)).trans (by decide))
  have pair (i : Fin 6) (l : List ℕ) (c : ℕ) (hl : l.length ≤ 107) (j : Fin 2342) :
      (W q i l c j).natDegree ≤ 31188 := by
    exact (natDegree_sub_le _ _).trans (max_le
      (natDegree_mul_le.trans ((Nat.add_le_add ((degShort l).trans hl) (h.hb i j)).trans
        (by decide))) (one j c))
  exact ⟨h.base.sound h.hm (fun j => one j baseRow),
    h.z.sound h.hm (pair 1 H0 right0 (by decide +kernel)),
    h.c.sound h.hm (pair 2 H1 right1 (by decide +kernel)),
    h.d.sound h.hm (pair 3 H2 right2 (by decide +kernel)),
    h.e.sound h.hm (pair 4 H3 right3 (by decide +kernel)),
    h.g.sound h.hm (pair 5 H4 right4 (by decide +kernel))⟩
#print axioms Checks.certified
end MF01.Fibre.Matrix176
