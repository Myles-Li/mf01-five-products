import NLA.MF01.Definitions
import NLA.MF01.GateAlgebra

/-! Closure, reuse, reflection and the degree gap for any number of gates. -/

open Polynomial

namespace MF01

variable {m n : ℕ} {V : Set ℝ[X]} {f g p : ℝ[X]}

lemma mem_extend (hf : f ∈ V) (g : ℝ[X]) : f ∈ extend V g :=
  ⟨0, f, hf, by simp⟩

lemma Program.const_mem (h : Program n V) (c : ℝ) : C c ∈ V := by
  induction h with
  | start => exact ⟨c, 0, by simp⟩
  | step _ _ _ ih => exact mem_extend ih _

lemma Program.add_mem (h : Program n V) (hf : f ∈ V) (hg : g ∈ V) : f + g ∈ V := by
  induction h generalizing f g with
  | start =>
    obtain ⟨c, d, rfl⟩ := hf
    obtain ⟨a, b, rfl⟩ := hg
    exact ⟨c+a, d+b, by rw [map_add, map_add]; ring⟩
  | step _ _ _ ih =>
    obtain ⟨c, s, hs, rfl⟩ := hf
    obtain ⟨d, t, ht, rfl⟩ := hg
    exact ⟨c+d, s+t, ih hs ht, by rw [map_add]; ring⟩

lemma Program.scale_mem (h : Program n V) (r : ℝ) (hf : f ∈ V) : C r * f ∈ V := by
  induction h generalizing f with
  | start =>
    obtain ⟨c, d, rfl⟩ := hf
    exact ⟨r*c, r*d, by rw [map_mul, map_mul]; ring⟩
  | step _ _ _ ih =>
    obtain ⟨c, s, hs, rfl⟩ := hf
    exact ⟨r*c, C r * s, ih hs, by rw [map_mul]; ring⟩

lemma Program.neg_mem (h : Program n V) (hf : f ∈ V) : -f ∈ V := by
  simpa using h.scale_mem (-1) hf

lemma Program.sub_mem (h : Program n V) (hf : f ∈ V) (hg : g ∈ V) : f - g ∈ V := by
  simpa [sub_eq_add_neg] using h.add_mem hf (h.neg_mem hg)

lemma Program.reflect (h : Program n V) :
    ∃ U, Program n U ∧ ∀ p ∈ V, p.comp (-X) ∈ U := by
  induction h with
  | start =>
    refine ⟨initial, .start, ?_⟩
    rintro p ⟨c,d,rfl⟩
    exact ⟨c, -d, by simp [add_comp]⟩
  | @step n V f g _ hf hg ih =>
    obtain ⟨U,hU,hu⟩ := ih
    refine ⟨_, .step hU (hu f hf) (hu g hg), ?_⟩
    rintro p ⟨r,q,hq,rfl⟩
    exact ⟨r, q.comp (-X), hu q hq, by rw [add_comp,C_mul_comp,mul_comp]⟩

lemma Realizable.mirror (h : Realizable m p) : Realizable m (-(p.comp (-X))) := by
  obtain ⟨n,hn,V,hV,hp⟩ := h
  obtain ⟨U,hU,hu⟩ := hV.reflect
  exact ⟨n, hn, U, hU, hU.neg_mem (hu _ hp)⟩

lemma initial_degree (hp : p ∈ initial) : p.natDegree ≤ 1 := by
  obtain ⟨c,d,rfl⟩ := hp
  rw [natDegree_C_add]
  exact (natDegree_C_mul_le _ _).trans natDegree_X_le

lemma Program.degree_bound (h : Program n V) (hp : p ∈ V) : p.natDegree ≤ 2^n := by
  induction h generalizing p with
  | start => exact initial_degree hp
  | @step n V f g _ hf hg ih =>
    obtain ⟨r,q,hq,rfl⟩ := hp
    apply (gate_bound r f g q).trans
    rw [pow_succ]
    have := ih hf
    have := ih hg
    have := ih hq
    omega

/-- Any state is either uniformly low, or every available polynomial has
    maximal degree or at most half that degree. This stronger state invariant
    handles reuse and cancellation when passing to the next gate. -/
lemma Program.gap (h : Program n V) :
    (∀ p ∈ V, 4 * p.natDegree ≤ 3 * 2^n) ∨
    (∀ p ∈ V, p.natDegree = 2^n ∨ 2 * p.natDegree ≤ 2^n) := by
  induction h with
  | start =>
    right
    intro p hp
    have := initial_degree hp
    rw [pow_zero]
    omega
  | @step n V f g h hf hg ih =>
    have hdf := h.degree_bound hf
    have hdg := h.degree_bound hg
    have hd : 0 < 2^n := Nat.two_pow_pos n
    rw [pow_succ]
    by_cases he : f.natDegree = 2^n ∧ g.natDegree = 2^n
    · right
      rintro p ⟨r,q,hq,rfl⟩
      have hdq := h.degree_bound hq
      by_cases hr : r = 0
      · right
        simp only [hr, map_zero, zero_mul, zero_add]
        omega
      · exact Or.inl ((gate_full hd he.1 he.2 hdq hr).trans (Nat.mul_comm _ _))
    · left
      rintro p ⟨r,q,hq,rfl⟩
      have hdq := h.degree_bound hq
      have hgate := gate_bound r f g q
      rcases ih with hlow | hfull
      · have := hlow f hf
        have := hlow g hg
        omega
      · have := hfull f hf
        have := hfull g hg
        omega

lemma Realizable.degree_five (h : Realizable 5 p) :
    p.natDegree ≤ 24 ∨ (p.natDegree = 32 ∧ ∃ V, Program 5 V ∧ p ∈ V) := by
  obtain ⟨n,hn,V,hV,hp⟩ := h
  rcases hn.eq_or_lt with rfl|hlt
  · rcases hV.gap with hlow | hfull
    · have := hlow p hp
      left
      norm_num at this
      omega
    · have := hfull p hp
      norm_num at this
      exact this.elim (fun he => Or.inr ⟨he,V,hV,hp⟩) (fun _ => Or.inl (by omega))
  · have hdeg := hV.degree_bound hp
    have : 2^n ≤ 2^4 := Nat.pow_le_pow_right (by decide) (by omega)
    left
    omega

lemma Program.half_degree (h : Program (n+1) V) (hf : f ∈ V)
    (hdeg : f.natDegree = 2^(n+1)) (hp : p ∈ V) (hc : p.coeff (2^(n+1)) = 0) :
    p.natDegree ≤ 2^n := by
  rcases h.gap with hlow | hfull
  · have := hlow f hf
    have : 0 < 2^(n+1) := Nat.two_pow_pos _
    omega
  · rcases hfull p hp with he | hle
    · rw [← he, coeff_natDegree, leadingCoeff_eq_zero] at hc
      simp [hc]
    · rw [pow_succ] at hle
      omega

/-- Subtracting the leading multiple of any full-degree monic element
    recovers the previous state. -/
lemma lower_mem (h : Program n V) (hf : f ∈ V) (hg : g ∈ V)
    (hp : p ∈ extend V (f*g)) (hm : p.Monic) (hd : p.natDegree = 2^(n+1)) :
    ∀ q ∈ extend V (f*g), q - C (q.coeff (2^(n+1))) * p ∈ V := by
  obtain ⟨r,t,ht,rfl⟩ := hp
  have ht' := h.degree_bound ht
  have hd' := hd
  rw [pow_succ, Nat.mul_comm] at hd'
  obtain ⟨hdf,hdg,_⟩ := gate_inputs (Nat.two_pow_pos _) (h.degree_bound hf)
    (h.degree_bound hg) ht' hd'
  have hp' := monic_coeff_at hm hd
  have hn : 0 < 2^n := Nat.two_pow_pos n
  rw [coeff_add, coeff_C_mul, coeff_eq_zero_of_natDegree_lt
    (show t.natDegree < 2^(n+1) by rw [pow_succ]; omega), add_zero] at hp'
  rintro q ⟨s,u,hu,rfl⟩
  have hdu := h.degree_bound hu
  rw [coeff_add, coeff_C_mul, coeff_eq_zero_of_natDegree_lt
    (show u.natDegree < 2^(n+1) by rw [pow_succ]; omega), add_zero]
  have hx := h.sub_mem hu (h.scale_mem (s * (f*g).coeff (2^(n+1))) ht)
  have hh : (s * (f*g).coeff (2^(n+1))) * r = s := by
    rw [mul_assoc, mul_comm _ r, hp', mul_one]
  rw [mul_add, ← mul_assoc (C _) (C r), ← map_mul, hh, add_sub_add_left_eq_sub]
  exact hx

end MF01
