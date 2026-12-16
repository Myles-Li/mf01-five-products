import NLA.MF01.JetSpliceSum19
import NLA.MF01.JetOriginal19

/-! The short endpoint series leaves just the Frobenius displacement.
    Pure powers between the cutoff and 19 vanish with a factor 19. -/
open Polynomial
namespace MF01.JetRadix
open Axial

variable {R : Type*} [CommRing R] (z a : R) {d : ℕ}

lemma small_extra {i : ℕ} (hi : i ≤ d) :
    apply z a 0 (correction d false) i=extraTerm z a i := by
  have ht : i<d+1 := by omega
  simp only [apply,correction,List.getD,List.getElem?_map,List.getElem?_range ht,
    Option.map_some,Option.getD_some,eval_append,extraTerm,Bool.false_and]
  split_ifs <;> simp [JetRadix.eval,JetRadix.val,← C_mul_X_pow_eq_monomial]

theorem small_fixed (hd : d≤19) (h : EvenNegligible z a d) :
    sum z a 0 d (correction d false)=fixedPoly z a := by
  rw [JetRadix.sum]
  have he : ∑ i ∈ Finset.range (d+1), apply z a 0 (correction d false) i =
      ∑ i ∈ Finset.range (d+1), extraTerm z a i :=
    Finset.sum_congr rfl fun i hi => small_extra z a (Nat.le_of_lt_succ (Finset.mem_range.mp hi))
  rw [he,Finset.sum_range_succ',extraTerm,if_pos rfl,add_zero,fixedPoly]
  have hh (i : ℕ) : extraTerm z a (i+1)=
      C (z^i*a*(fixed.getD i 0:R))*X^(i+5) := by
    rw [extraTerm,if_neg (by omega),Nat.add_sub_cancel]
  simp only [hh]
  apply Finset.sum_subset (Finset.range_mono hd)
  intro i _ hi
  rw [Finset.mem_range] at hi
  have hx := h.1 i 1 (by omega) (by decide)
  rw [pow_one] at hx
  rw [hx,zero_mul,map_zero,zero_mul]

theorem small_base (hd : d<19) (hp : 19*z^(d+1)=0) :
    (1+C (-(2*z))*X)^19=sum z a 0 d (endpoint d)+C (-2*z^19)*X^19 := by
  let p (i : ℕ) := (C (-(2*z))*X)^i*C ((↑((19:ℕ).choose i)):R)
  have he (n : ℕ) :
      sum z a 0 n (endpoint n) = ∑ i ∈ Finset.range (n+1), p i :=
    Finset.sum_congr rfl fun i hi => endpoint_entry z a 0 n i (Nat.le_of_lt_succ (Finset.mem_range.mp hi))
  have hn (i : ℕ) (hi : d < i) : 19*z^i=0 := by
    rw [show z^i=z^(d+1)*z^(i-(d+1)) by rw [← pow_add,Nat.add_sub_of_le hi],← mul_assoc,hp,zero_mul]
  have hlast : p 19=C (-2*z^19)*X^19 := by
    dsimp only [p]
    rw [Nat.choose_self,Nat.cast_one,map_one,mul_one,mul_pow,← map_pow]
    have hu : (-(2*z))^19= -2*z^19 := by linear_combination -27594*hn 19 hd
    rw [hu]
  rw [← input_endpoint z a 0 19 le_rfl,he 19,he d,Finset.sum_range_succ,hlast]
  congr 1
  symm
  apply Finset.sum_subset (Finset.range_mono hd)
  intro i hi hi'
  rw [Finset.mem_range] at hi hi'
  have hc : 19 ∣ (19:ℕ).choose i := by
    exact (show ∀ n : Fin 19, n.val≠0 → 19 ∣ (19:ℕ).choose n.val by decide)
      ⟨i,hi⟩ (by simp;omega)
  obtain ⟨u,hu⟩ := hc
  unfold p
  rw [mul_pow,← map_pow,mul_right_comm,← map_mul,hu,Nat.cast_mul,Nat.cast_ofNat,
    show (-(2*z))^i*(19*(u:R))=(-2:R)^i*(u:R)*(19*z^i) by
      rw [show -(2*z)=(-2:R)*z by ring,mul_pow];ring,hn i (by omega),mul_zero,map_zero,zero_mul]

lemma endpoint_origin (d : ℕ) : sum (0:R) 0 0 d (endpoint d)=1 := by
  rw [JetRadix.sum,Finset.sum_eq_single_of_mem 0 (show 0∈Finset.range (d+1) by simp),
    endpoint_entry _ _ _ _ _ (by omega)]
  · simp
  intro i hi hn
  rw [Finset.mem_range] at hi
  rw [endpoint_entry _ _ _ _ _ (by omega)]
  simp [hn]

lemma splice_end (t : R) (h : valid true d (endpoint d))
    (hz : t*z*19=0) (ha : t*a=0) (hq : t∣z^19) :
    Splice (C t) (sum z a 0 d (endpoint d)) (1+C (-2*z^19)*X^19) 1 := by
  have he := ann_sum h hz ha
  rw [endpoint_origin] at he
  refine ⟨he,?_⟩
  rw [add_sub_cancel_left]
  exact dvd_mul_of_dvd_left (map_dvd C (dvd_mul_of_dvd_right hq _)) _

end MF01.JetRadix
