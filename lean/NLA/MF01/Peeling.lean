import NLA.MF01.Program

/-! Repeated monic square completion inside the actual preceding states. -/

open Polynomial

namespace MF01

variable {n : ℕ} {V U T : Set ℝ[X]} {p S B f g : ℝ[X]}

/-- Given a monic product plus a free term, complete its square and
    keep the error in the same state. The previous state need not be
    uniquely represented. -/
lemma complete_square (h : Program (n+1) U) (hf : f ∈ U) (hg : g ∈ U)
    (hmf : f.Monic) (hmg : g.Monic)
    (hdf : f.natDegree = 2^(n+1)) (hdg : g.natDegree = 2^(n+1))
    {q : ℝ[X]} (hq : q ∈ U) :
    ∃ S D W : ℝ[X], S ∈ U ∧ S.Monic ∧ S.natDegree = 2^(n+1) ∧
      D ∈ U ∧ W ∈ U ∧ D.natDegree ≤ 2^n ∧ W.natDegree ≤ 2^n ∧
      S^2 - (f*g+q) = D^2 - C ((D.coeff (2^n))^2) * S + W := by
  let D := C (1/2:ℝ) * (f - g)
  let A := C (1/2:ℝ) * (f + g)
  have hD := h.scale_mem (1/2) (h.sub_mem hf hg)
  have hA := h.scale_mem (1/2) (h.add_mem hf hg)
  have hcD : D.coeff (2^(n+1)) = 0 := by
    dsimp [D]
    rw [coeff_C_mul, coeff_sub, monic_coeff_at hmf hdf,
      monic_coeff_at hmg hdg, sub_self, mul_zero]
  have hcA : A.coeff (2^(n+1)) = 1 := by
    dsimp [A]
    rw [coeff_C_mul, coeff_add, monic_coeff_at hmf hdf, monic_coeff_at hmg hdg]
    norm_num
  have hdD : D.natDegree ≤ 2^n := h.half_degree hf hdf hD hcD
  have hn := Nat.two_pow_pos n
  have hx : 2 * 2^n = 2^(n+1) := by rw [pow_succ,Nat.mul_comm]
  have hres := square_residual hn hdD (hx.symm ▸ hcA : A.coeff (2*2^n) = 1) q
  rw [hx] at hres
  let s := q.coeff (2^(n+1))
  let k := D.coeff (2^n)
  let t := (s-k^2)/2
  let S := A + C t
  let W := C s * S - C (t^2) - q
  have hS : S ∈ U := h.add_mem hA (h.const_mem t)
  have hW : W ∈ U := h.sub_mem (h.sub_mem (h.scale_mem s hS) (h.const_mem _)) hq
  have hcs : S.coeff (2^(n+1)) = 1 := by
    simp [S, coeff_add, coeff_C, hcA]
  have hds := h.degree_bound hS
  have hhalf : C (1/2 : ℝ) + C (1/2) = (1 : ℝ[X]) := by
    rw [← map_add, show (1/2:ℝ) + 1/2 = 1 by norm_num, map_one]
  have hf' : A + D = f := by
    calc
      _ = (C (1/2:ℝ) + C (1/2)) * f := by dsimp [A,D]; ring
      _ = f := by rw [hhalf,one_mul]
  have hg' : A - D = g := by
    calc
      _ = (C (1/2:ℝ) + C (1/2)) * g := by dsimp [A,D]; ring
      _ = g := by rw [hhalf,one_mul]
  refine ⟨S,D,W,hS,monic_of_natDegree_le_of_coeff_eq_one _ hds hcs,
    natDegree_eq_of_le_of_coeff_ne_zero hds (by rw [hcs]; exact one_ne_zero),
    hD,hW,hdD,h.half_degree hf hdf hW hres.2.1,?_⟩
  rw [← hf', ← hg']
  exact hres.1

structure Peel (n : ℕ) (V U : Set ℝ[X]) (p S : ℝ[X]) : Prop where
  prev : Program (n+1) U
  reuse : U ⊆ V
  mem : S ∈ U
  monic : S.Monic
  degree : S.natDegree = 2^(n+1)
  lower : ∀ q ∈ V, q - C (q.coeff (2^(n+2))) * p ∈ U
  residual : ∃ D W : ℝ[X], D ∈ U ∧ W ∈ U ∧ D.natDegree ≤ 2^n ∧ W.natDegree ≤ 2^n ∧
    S^2 - p = D^2 - C ((D.coeff (2^n))^2) * S + W

lemma Program.peel (h : Program (n+2) V) (hp : p ∈ V)
    (hm : p.Monic) (hd : p.natDegree = 2^(n+2)) : ∃ U S, Peel n V U p S := by
  cases h with
  | @step _ U f g hU hf hg =>
    have hlo := lower_mem hU hf hg hp hm hd
    obtain ⟨r,q,hq,rfl⟩ := hp
    rw [pow_succ _ (n+1),Nat.mul_comm] at hd
    have hn := Nat.two_pow_pos (n+1)
    have hdq := hU.degree_bound hq
    obtain ⟨hdf,hdg,_⟩ := gate_inputs hn (hU.degree_bound hf) (hU.degree_bound hg) hdq hd
    have he := monic_product_gate hn hdf hdg hdq hd hm
    obtain ⟨hmf,hdf'⟩ := normalize_gate hn hdf
    obtain ⟨hmg,hdg'⟩ := normalize_gate hn hdg
    obtain ⟨S,D,W,hS,hmS,hdS,hD,hW,hdD,hdW,he'⟩ :=
      complete_square hU (hU.scale_mem _ hf) (hU.scale_mem _ hg) hmf hmg hdf' hdg' hq
    rw [← he] at he'
    exact ⟨U,S,hU,fun _ hq' => mem_extend hq' _,hS,hmS,hdS,hlo,D,W,hD,hW,hdD,hdW,he'⟩

lemma Peel.basic_bound (h : Peel n V U p S) : (S^2-p).natDegree ≤ 2^(n+1) := by
  obtain ⟨D,W,_,_,hdD,hdW,he⟩ := h.residual
  rw [he]
  have hdS := h.degree
  apply natDegree_add_le_of_degree_le
  · apply (natDegree_sub_le _ _).trans
    apply max_le
    · rw [natDegree_pow, pow_succ]
      omega
    · exact (natDegree_C_mul_le _ _).trans hdS.le
  · rw [pow_succ]
    omega

lemma Peel.smaller (h : Peel n V U p S) {q : ℝ[X]} (hq : q ∈ V)
    (hdq : q.natDegree ≤ 2^(n+1)) : q ∈ U := by
  have hn := Nat.two_pow_pos (n+1)
  have hx : q.natDegree < 2^(n+2) := by rw [pow_succ _ (n+1)]; omega
  simpa [coeff_eq_zero_of_natDegree_lt hx] using h.lower q hq

variable {L : Set ℝ[X]} {Q : ℝ[X]}

/-- Propagate three adjacent square completions. The error is expressed
    using elements of two smaller states, with no division by a coordinate. -/
lemma Peel.expand (h : Peel (n+2) V U p S) (hs : Peel (n+1) U T S B)
    (hb : Peel n T L B Q) :
    ∃ (k : ℝ) (A W : ℝ[X]), A ∈ L ∧ W ∈ T ∧
      S^2-p = C (k^2) * (B^2-S) + C (2*k) * B * A + A^2 + W := by
  obtain ⟨D,W,hD,hW,hdD,hdW,he⟩ := h.residual
  have hD' := hs.smaller hD hdD
  have hW' := hs.smaller hW hdW
  let k := D.coeff (2^(n+2))
  let A := D - C k * B
  have ha : A ∈ L := hb.lower D hD'
  have hda : C k * B + A = D := by dsimp [A]; ring
  exact ⟨k,A,W,ha,hW',he.trans (by
    rw [← second_residual, hda])⟩

lemma Peel.strong_bound (h : Peel (n+2) V U p S) (hs : Peel (n+1) U T S B)
    (hb : Peel n T L B Q) : (S^2-p).natDegree ≤ 3 * 2^(n+1) := by
  obtain ⟨k,A,W,ha,hw,he⟩ := h.expand hs hb
  have hex : 2^(n+2) = 2 * 2^(n+1) := by rw [pow_succ _ (n+1), Nat.mul_comm]
  rw [he, ← second_residual]
  exact residual_bound k (hs.degree.trans hex).le (hb.prev.degree_bound ha)
    (hs.basic_bound.trans hex.le) ((hs.prev.degree_bound hw).trans hex.le)

end MF01
