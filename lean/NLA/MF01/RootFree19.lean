import NLA.MF01.Frobenius19

open Polynomial

namespace MF01.Hermite19

variable {F : Type*} [Field F] {P S B L E : F[X]}

/-- Last two high rows written using a monic long division with no inversions. -/
def tailRows (b g : ℕ → F) : Prop :=
  let q4 := g 12
  let q3 := g 11 - b 7*q4
  let q2 := g 10 - b 7*q3 - b 6*q4
  let q1 := g 9 - b 7*q2 - b 6*q3 - b 5*q4
  let e8 := g 8 - b 7*q1 - b 6*q2 - b 5*q3 - b 4*q4
  let e7 := g 7 - b 6*q1 - b 5*q2 - b 4*q3 - b 3*q4
  2*q3 = b 7*q4 ∧ e7 = b 7*e8

lemma coeff_short
    (hl : L.natDegree ≤ 4) (hz : L.coeff 0 = 0) (n : ℕ) (hn : 7 ≤ n) :
    (B*L).coeff n = B.coeff (n-1)*L.coeff 1 + B.coeff (n-2)*L.coeff 2 +
      B.coeff (n-3)*L.coeff 3 + B.coeff (n-4)*L.coeff 4 := by
  rw [mul_comm,coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => L.coeff i * B.coeff j) n]
  have hcut : (∑ i ∈ Finset.range (n+1), L.coeff i * B.coeff (n-i)) =
      ∑ i ∈ Finset.range 5, L.coeff i * B.coeff (n-i) := by
    symm
    apply Finset.sum_subset (Finset.range_mono (by omega))
    intro i _ hi
    rw [Finset.mem_range] at hi
    rw [coeff_eq_zero_of_natDegree_lt (show L.natDegree < i by omega),zero_mul]
  rw [hcut]
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,hz,zero_mul,zero_add]
  ring

lemma get_tail_rows (h : Six P S B L E) :
    tailRows B.coeff (S^2-P).coeff := by
  have hd := h.degB
  have he := h.degE
  have high (n : ℕ) (hn : 8 < n) : B.coeff n = 0 :=
    coeff_eq_zero_of_natDegree_lt (hd.trans_lt hn)
  have highE (n : ℕ) (hn : 8 < n) : E.coeff n = 0 :=
    coeff_eq_zero_of_natDegree_lt (he.trans_lt hn)
  have row (n : ℕ) (hn : 7 ≤ n) : (S^2-P).coeff n =
      B.coeff (n-1)*L.coeff 1 + B.coeff (n-2)*L.coeff 2 +
      B.coeff (n-3)*L.coeff 3 + B.coeff (n-4)*L.coeff 4 + E.coeff n := by
    rw [h.quotient,coeff_add,coeff_short h.degL h.zeroL n hn]
  unfold tailRows
  rw [row 12 (by decide),row 11 (by decide),row 10 (by decide),row 9 (by decide),
      row 8 (by decide),row 7 (by decide)]
  norm_num only [Nat.reduceSub,high 9 (by decide),high 10 (by decide),high 11 (by decide),
    highE 9 (by decide),highE 10 (by decide),highE 11 (by decide),highE 12 (by decide),
    h.topB,zero_mul,one_mul,zero_add,add_zero]
  constructor
  · convert h.skewL using 1
    ring
  · convert h.skewE using 1 <;> ring

noncomputable def rootCoeff (p : F[X]) (n : ℕ) : F := (p^10).coeff (304+n)

noncomputable def errorCoeff (p : F[X]) (n : ℕ) : F :=
  (∑ x ∈ Finset.antidiagonal n, rootCoeff p x.1 * rootCoeff p x.2) - p.coeff n

/-- A necessary condition on P itself, without unknown square roots,
    quotients, multiplicative parameters or nonzero divisions. -/
def rootFree (p : F[X]) : Prop :=
  (p^5).coeff 151 = 0 ∧ (p^10).coeff 303 = 0 ∧ (p^10).coeff 302 = 0 ∧
  (p^10).coeff 301 = (rootCoeff p 15)^19 ∧
  tailRows (fun i => (p^5).coeff (152+i)) (errorCoeff p)

lemma root_free [CharP F 19] (h : Six P S B L E) : rootFree P := by
  obtain ⟨h9,h17,h18,h19⟩ := frobenius_rows h
  obtain ⟨hs,hb⟩ := power_rows h
  have hS : rootCoeff P = S.coeff := funext fun i => (hs i).symm
  have hB : (fun i => (P^5).coeff (152+i)) = B.coeff := funext fun i => (hb i).symm
  have hG : errorCoeff P = (S^2-P).coeff := by
    funext n
    rw [errorCoeff,hS,sq,coeff_sub,coeff_mul]
  exact ⟨h9,h17,h18,by rw [hS];exact h19,by rw [hG,hB];exact get_tail_rows h⟩

open IsLocalRing in
theorem root_free_system (hc : Candidate 9 19) :
    ∃ V : ValuationSubring K, CharP (ResidueField V) 19 ∧
    ∃ (z a b : ResidueField V) (m : (ResidueField V)[X]),
      m.Monic ∧ m.natDegree = 4 ∧ (z = 0 ∨ a = 0) ∧
      (z = 0 → m = X^4 → a = 0 ∧ b ≠ 0) ∧
      rootFree ((X+C z)^9*(X^19-C (z^19))*m +
        (C (b*9)*X^19 + C (a*12)*X^27)) := by
  obtain ⟨V,hp,z,a,b,m,s,r,l,e,hm,hd,ha,hn,h⟩ := refined_residue hc
  let _ : CharP (ResidueField V) 19 := hp
  have : Fact (Nat.Prime 19) := ⟨by decide⟩
  have h9 : (3985034625:ResidueField V) = 9 := by
    exact_mod_cast CharP.natCast_eq_natCast' (ResidueField V) 19 (a:=3985034625) (b:=9) (by decide)
  have h12 : (82225:ResidueField V) = 12 := by
    exact_mod_cast CharP.natCast_eq_natCast' (ResidueField V) 19 (a:=82225) (b:=12) (by decide)
  rw [h9,h12,sub_pow_char (p:=19),← map_pow C] at h
  exact ⟨V,hp,z,a,b,m,hm,hd,ha,hn,root_free h⟩

end MF01.Hermite19
