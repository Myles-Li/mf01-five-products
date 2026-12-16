import NLA.MF01.Dilation

/-! A triangular argument over an arbitrary subring. Two must be
    invertible only when extracting coefficients of square roots. -/

open Polynomial

namespace MF01

variable {K : Type*} [Field K] {V : Subring K} {f g P S B L E : K[X]} {d : ℕ}

def CoeffIn (V : Subring K) (p : K[X]) : Prop := ∀ i, p.coeff i ∈ V

lemma CoeffIn.mul (hf : CoeffIn V f) (hg : CoeffIn V g) : CoeffIn V (f*g) := by
  intro n
  rw [coeff_mul]
  exact V.sum_mem fun _ _ => V.mul_mem (hf _) (hg _)

lemma CoeffIn.sub (hf : CoeffIn V f) (hg : CoeffIn V g) : CoeffIn V (f-g) := by
  intro n
  rw [coeff_sub]
  exact V.sub_mem (hf _) (hg _)

lemma CoeffIn.lift (hf : CoeffIn V f) : ∃ q : V[X], q.map V.subtype = f :=
  (mem_lifts _).mp ((lifts_iff_coeff_lifts _).mpr (fun i => ⟨⟨_,hf i⟩,rfl⟩))

lemma CoeffIn.square_part (hf : CoeffIn V f) (hne : (2:K) ≠ 0) (hu : (2:K)⁻¹ ∈ V)
    (hd : g.natDegree ≤ d) (hm : g.coeff d = 1) (hr : (g^2-f).natDegree < d) :
    CoeffIn V g := by
  intro i
  induction hn : d-i using Nat.strong_induction_on generalizing i with
  | h n ih =>
    by_cases hhi : d < i
    · rw [coeff_eq_zero_of_natDegree_lt (hd.trans_lt hhi)]
      exact V.zero_mem
    by_cases he : i=d
    · rw [he,hm]
      exact V.one_mem
    have hlt : i < d := by omega
    have hcoeff := coeff_eq_zero_of_natDegree_lt
      (show (g^2-f).natDegree < d+i by omega)
    rw [coeff_sub,sub_eq_zero,sq,coeff_mul] at hcoeff
    let J := Finset.antidiagonal (d+i)
    let F (x : ℕ × ℕ) := g.coeff x.1 * g.coeff x.2
    have hu1 : (d,i) ∈ J := Finset.mem_antidiagonal.mpr rfl
    have hu2 : (i,d) ∈ J.erase (d,i) := by simp [J,he,Finset.mem_antidiagonal,add_comm]
    have hs : ∑ x ∈ (J.erase (d,i)).erase (i,d), F x ∈ V := by
      apply V.sum_mem
      rintro ⟨a,b⟩ hab
      obtain ⟨hne,hab⟩ := Finset.mem_erase.mp hab
      obtain ⟨hne',hab⟩ := Finset.mem_erase.mp hab
      have heq : a+b = d+i := Finset.mem_antidiagonal.mp hab
      have hh1 : ¬ (a = i ∧ b = d) := fun h => hne (Prod.ext h.1 h.2)
      have hh2 : ¬ (a = d ∧ b = i) := fun h => hne' (Prod.ext h.1 h.2)
      by_cases ha : d < a
      · rw [show F (a,b) = g.coeff a*g.coeff b from rfl,
          coeff_eq_zero_of_natDegree_lt (hd.trans_lt ha),zero_mul]
        exact V.zero_mem
      by_cases hb : d < b
      · rw [show F (a,b) = g.coeff a*g.coeff b from rfl,
          coeff_eq_zero_of_natDegree_lt (hd.trans_lt hb),mul_zero]
        exact V.zero_mem
      exact V.mul_mem (ih (d-a) (by omega) a rfl) (ih (d-b) (by omega) b rfl)
    change ∑ x ∈ J, F x = f.coeff (d+i) at hcoeff
    rw [← Finset.sum_erase_add _ _ hu1,← Finset.sum_erase_add _ _ hu2] at hcoeff
    have hh := V.sub_mem (hf (d+i)) hs
    rw [← hcoeff] at hh
    have h2 : 2 * g.coeff i ∈ V := by
      simpa [F,hm,add_assoc,two_mul] using hh
    simpa [← mul_assoc,inv_mul_cancel₀ hne] using V.mul_mem hu h2

lemma CoeffIn.quotient (hf : CoeffIn V f) (hB : CoeffIn V B)
    (hdb : B.natDegree ≤ d) (hb : B.coeff d = 1) (hz : L.coeff 0 = 0)
    (hq : f = B*L+E) (he : E.natDegree ≤ d) : CoeffIn V L := by
  intro i
  induction hn : L.natDegree-i using Nat.strong_induction_on generalizing i with
  | h n ih =>
    by_cases hhi : L.natDegree < i
    · rw [coeff_eq_zero_of_natDegree_lt hhi]
      exact V.zero_mem
    by_cases hi : i = 0
    · rw [hi,hz]
      exact V.zero_mem
    have hcoeff := hf (d+i)
    rw [hq,coeff_add,coeff_eq_zero_of_natDegree_lt (show E.natDegree < d+i by omega),
      add_zero,coeff_mul] at hcoeff
    let J := Finset.antidiagonal (d+i)
    let F (x : ℕ × ℕ) := B.coeff x.1 * L.coeff x.2
    have hu : (d,i) ∈ J := Finset.mem_antidiagonal.mpr rfl
    have hs : ∑ x ∈ J.erase (d,i), F x ∈ V := by
      apply V.sum_mem
      rintro ⟨a,b⟩ hab
      obtain ⟨hne,hab⟩ := Finset.mem_erase.mp hab
      have heq : a+b = d+i := Finset.mem_antidiagonal.mp hab
      have hh : ¬ (a = d ∧ b = i) := fun h => hne (Prod.ext h.1 h.2)
      by_cases ha : d < a
      · rw [show F (a,b) = B.coeff a*L.coeff b from rfl,
          coeff_eq_zero_of_natDegree_lt (hdb.trans_lt ha),zero_mul]
        exact V.zero_mem
      by_cases hl : L.natDegree < b
      · rw [show F (a,b) = B.coeff a*L.coeff b from rfl,
          coeff_eq_zero_of_natDegree_lt hl,mul_zero]
        exact V.zero_mem
      have hb' : i < b := by omega
      exact V.mul_mem (hB a) (ih (L.natDegree-b) (by omega) b rfl)
    change ∑ x ∈ J, F x ∈ V at hcoeff
    rw [← Finset.sum_erase_add _ _ hu] at hcoeff
    simpa [F,hb] using V.sub_mem hcoeff hs

lemma Six.lift (h : Six P S B L E) (hp : CoeffIn V P) (hne : (2:K) ≠ 0)
    (hu : (2:K)⁻¹ ∈ V) :
    ∃ p s b l e : V[X], Six p s b l e ∧ p.map V.subtype = P ∧ s.map V.subtype = S ∧
      b.map V.subtype = B ∧ l.map V.subtype = L ∧ e.map V.subtype = E := by
  have hs := hp.square_part hne hu h.degS h.topS (h.degG.trans_lt (by decide))
  have hb := hs.square_part hne hu h.degB h.topB (h.degJ.trans_lt (by decide))
  have hg : CoeffIn V (S^2-P) := by rw [sq]; exact (hs.mul hs).sub hp
  have hl := hg.quotient hb h.degB h.topB h.zeroL h.quotient h.degE
  have he : CoeffIn V E := by
    have hx := hg.sub (hb.mul hl)
    rwa [h.quotient,add_sub_cancel_left] at hx
  obtain ⟨p,ep⟩ := hp.lift
  obtain ⟨s,es⟩ := hs.lift
  obtain ⟨b,eb⟩ := hb.lift
  obtain ⟨l,el⟩ := hl.lift
  obtain ⟨e,ee⟩ := he.lift
  refine ⟨p,s,b,l,e,?_,ep,es,eb,el,ee⟩
  apply Six.of_injective V.subtype Subtype.val_injective
  rwa [ep,es,eb,el,ee]

end MF01
