import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Polynomial.Monic
import Mathlib.Algebra.Polynomial.Degree.Domain
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! Polynomial identities underlying full-degree product gates. -/

open Polynomial

namespace MF01

variable {d : ℕ} {f g q : ℝ[X]} {r : ℝ}

lemma gate_bound (r : ℝ) (f g q : ℝ[X]) :
    (C r * (f * g) + q).natDegree ≤ max (f.natDegree + g.natDegree) q.natDegree :=
  (natDegree_add_le _ _).trans (max_le_max ((natDegree_C_mul_le _ _).trans
    natDegree_mul_le) le_rfl)

lemma gate_full (hd : 0 < d) (hf : f.natDegree = d) (hg : g.natDegree = d)
    (hq : q.natDegree ≤ d) (hr : r ≠ 0) :
    (C r * (f * g) + q).natDegree = 2 * d := by
  have hf' := ne_zero_of_natDegree_gt (hd.trans_eq hf.symm)
  have hg' := ne_zero_of_natDegree_gt (hd.trans_eq hg.symm)
  have htop : (C r * (f * g)).natDegree = 2 * d := by
    rw [natDegree_C_mul hr, natDegree_mul hf' hg', hf, hg, two_mul]
  rw [natDegree_add_eq_left_of_natDegree_lt (by omega : q.natDegree < (C r * (f * g)).natDegree),
    htop]

lemma gate_inputs (hd : 0 < d) (hf : f.natDegree ≤ d) (hg : g.natDegree ≤ d)
    (hq : q.natDegree ≤ d) (hout : (C r * (f * g) + q).natDegree = 2 * d) :
    f.natDegree = d ∧ g.natDegree = d ∧ r ≠ 0 := by
  have h := gate_bound r f g q
  rw [hout] at h
  refine ⟨by omega, by omega, ?_⟩
  intro hr
  simp [hr] at hout
  omega

lemma monic_coeff_at (hf : f.Monic) (he : f.natDegree = d) : f.coeff d = 1 := by
  rw [← he, coeff_natDegree, hf.leadingCoeff]

/-- Normalization is applied only to a polynomial of strictly positive degree. -/
lemma normalize_gate (hd : 0 < d) (hf : f.natDegree = d) :
    (C f.leadingCoeff⁻¹ * f).Monic ∧ (C f.leadingCoeff⁻¹ * f).natDegree = d := by
  have hn := ne_zero_of_natDegree_gt (hd.trans_eq hf.symm)
  have hl := leadingCoeff_ne_zero.mpr hn
  exact ⟨by rw [Monic, leadingCoeff_mul, leadingCoeff_C, inv_mul_cancel₀ hl],
    (natDegree_C_mul (inv_ne_zero hl)).trans hf⟩

lemma monic_product_gate (hd : 0 < d) (hf : f.natDegree = d) (hg : g.natDegree = d)
    (hq : q.natDegree ≤ d) (hout : (C r * (f * g) + q).natDegree = 2 * d)
    (hm : (C r * (f * g) + q).Monic) :
    C r * (f * g) = (C f.leadingCoeff⁻¹ * f) * (C g.leadingCoeff⁻¹ * g) := by
  have h := monic_coeff_at hm hout
  rw [coeff_add, coeff_C_mul, two_mul, coeff_mul_add_eq_of_natDegree_le hf.le hg.le,
    coeff_eq_zero_of_natDegree_lt (show q.natDegree < d + d by omega), add_zero,
    ← hf, coeff_natDegree, hf, ← hg, coeff_natDegree] at h
  have hr : r = f.leadingCoeff⁻¹ * g.leadingCoeff⁻¹ := by
    rw [← mul_inv]
    exact eq_inv_of_mul_eq_one_left h
  rw [hr, map_mul]
  ring

/-- The correction after averaging the monic inputs eliminates degree 2d.
    The residual is kept explicitly for the next lower state. -/
lemma square_residual (hd : 0 < d) (hD : f.natDegree ≤ d) (hT : g.coeff (2*d) = 1)
    (q : ℝ[X]) :
    let s := q.coeff (2*d)
    let k := f.coeff d
    let t := (s-k^2)/2
    let S := g + C t
    let W := C s * S - C (t^2) - q
    S^2 - ((g+f) * (g-f) + q) = f^2 - C (k^2) * S + W ∧
      W.coeff (2*d) = 0 ∧ (f^2 - C (k^2) * S + W).coeff (2*d) = 0 := by
  intro s k t S W
  have ht : (2:ℝ) * t + k^2 = s := by dsimp [t]; ring
  have ht' : (2:ℝ[X]) * C t + C (k^2) = C s := by
    simpa [← one_add_one_eq_two] using congrArg (C : ℝ →+* ℝ[X]) ht
  have hn : 2*d ≠ 0 := by omega
  have hs : S.coeff (2*d) = 1 := by simp [S, coeff_add, coeff_C, hn, hT]
  have hw : W.coeff (2*d) = 0 := by
    simp only [W, coeff_sub, coeff_C_mul, hs, coeff_C, if_neg hn, s, mul_one, sub_zero, sub_self]
  refine ⟨?_, hw, ?_⟩
  · dsimp [W, S]
    rw [← ht', map_pow C t]
    ring
  · rw [coeff_add, hw, coeff_sub, coeff_C_mul, hs, sq, two_mul,
      coeff_mul_add_eq_of_natDegree_le hD hD]
    dsimp [k]
    ring

/-- Uniqueness of the monic polynomial part of a square root at infinity. -/
lemma square_part_unique {p : ℝ[X]} (hf : f.Monic) (hg : g.Monic)
    (hdf : f.natDegree = d) (hdg : g.natDegree = d)
    (h1 : (f^2 - p).natDegree < d) (h2 : (g^2 - p).natDegree < d) : f = g := by
  have hcoeff : (f + g).coeff d ≠ 0 := by
    rw [coeff_add, monic_coeff_at hf hdf, monic_coeff_at hg hdg]
    norm_num
  have hsum := le_natDegree_of_ne_zero hcoeff
  have hn := ne_zero_of_natDegree_gt ((Nat.zero_le _).trans_lt (h1.trans_le hsum))
  have hdeg : ((f-g)*(f+g)).natDegree < d := by
    rw [show (f-g)*(f+g) = (f^2-p) - (g^2-p) by ring]
    exact (natDegree_sub_le _ _).trans_lt (max_lt h1 h2)
  by_contra hne
  rw [natDegree_mul (sub_ne_zero.mpr hne) hn] at hdeg
  omega

/-- The second expansion introduces no division by k. -/
lemma second_residual (k : ℝ) (B U S W : ℝ[X]) :
    (C k * B + U)^2 - C (k^2) * S + W =
      C (k^2) * (B^2 - S) + C (2*k) * B * U + U^2 + W := by
  rw [map_pow, map_mul, show C (2:ℝ) = (2:ℝ[X]) by
    rw [← one_add_one_eq_two, map_add, map_one, one_add_one_eq_two]]
  ring

lemma residual_bound {B U S W : ℝ[X]} (k : ℝ) (hB : B.natDegree ≤ 2*d)
    (hU : U.natDegree ≤ d) (hJ : (B^2-S).natDegree ≤ 2*d) (hW : W.natDegree ≤ 2*d) :
    ((C k * B + U)^2 - C (k^2) * S + W).natDegree ≤ 3*d := by
  rw [second_residual]
  apply natDegree_add_le_of_degree_le _ (by omega)
  apply natDegree_add_le_of_degree_le _ (by rw [natDegree_pow]; omega)
  apply natDegree_add_le_of_degree_le ((natDegree_C_mul_le _ _).trans (by omega))
  apply natDegree_mul_le.trans
  have := natDegree_C_mul_le (2*k) B
  omega

end MF01
