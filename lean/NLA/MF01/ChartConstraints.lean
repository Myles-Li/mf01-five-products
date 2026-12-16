import NLA.MF01.Reduction19

/-! Consequences of the two rescalings of a common Hermite coefficient.
    These identities also cover the collision of the endpoints. -/

open IsLocalRing Polynomial

namespace MF01

variable {K : Type*} [Field K] {p : ℕ} {ι : Type*} {w : ι → ℕ} {x : ι → K}

/-- The two normalized coordinates coming from g are not independent.
    The coordinate containing p has zero residue at every unit-distance
    chart; if it survives, the endpoints coincide after reduction. -/
def RestrictedChart (p : ℕ) {ι : Type*} (w : ι → ℕ) (x : ι → K)
    (z a b : ι) (k : ℕ) : Prop :=
  ∃ V : ValuationSubring K, CharP (ResidueField V) p ∧
  ∃ c : K, c ≠ 0 ∧ ∃ y : ι → V,
    (∀ i, (y i : K) * c^(w i) = x i) ∧ (∃ i, residue V (y i) = 1) ∧
    y z ≠ 0 ∧ y b ≠ 0 ∧ y a * (y z)^k = (p:V) * y b ∧
    (residue V (y z) = 0 ∨ residue V (y a) = 0)

lemma chart_constraint (h : ValuationChart p w x) (z a b : ι) (k : ℕ)
    (hz : x z = 1) (ha : x a = (p:K)*x b) (hb : x b ≠ 0)
    (wz : w z = 1) (hw : w b = w a + k) : RestrictedChart p w x z a b k := by
  obtain ⟨V,hV,c,hc,y,hy,hi⟩ := h
  have hz' := hy z
  rw [hz,wz,pow_one] at hz'
  have hnz : y z ≠ 0 := by
    intro he
    simp [he] at hz'
  have hnb : y b ≠ 0 := by
    intro he
    have := hy b
    rw [he] at this
    exact hb (by simpa using this.symm)
  have hid : y a * (y z)^k = (p:V) * y b := by
    apply Subtype.ext
    change (y a : K) * (y z : K)^k = ((p:V):K) * (y b : K)
    have hcast : ((p:V):K) = (p:K) := by simp
    rw [hcast]
    apply mul_right_cancel₀ (pow_ne_zero (w b) hc)
    rw [mul_assoc (p:K),hy,← ha,← hy a,hw,pow_add]
    calc
      _ = (y a:K) * c^(w a) * ((y z:K)*c)^k := by rw [mul_pow]; ring
      _ = _ := by rw [hz',one_pow,mul_one]
  refine ⟨V,hV,c,hc,y,hy,hi,hnz,hnb,hid,?_⟩
  have hr := congrArg (residue V) hid
  let _ : CharP (ResidueField V) p := hV
  rw [map_mul,map_pow,map_mul,map_natCast,CharP.cast_eq_zero _ p,zero_mul] at hr
  rcases mul_eq_zero.mp hr with h|h
  · exact .inr h
  · exact .inl (by by_contra hn; exact pow_ne_zero k hn h)

namespace Hermite19

lemma restricted (hc : Candidate 9 19) :
    ∃ (M S B L E : ℝ[X]) (g t w : ℝ), M.Monic ∧ M.natDegree = 4 ∧ g ≠ 0 ∧ t ≠ 0 ∧
      Rows ((X+1)^9*(X-1)^19*M+C g*H-C t) S B L E w ∧
      RestrictedChart 19 weight (fun i => algebraMap ℝ AlgClosureReal (coord M g i))
        none (some (.inr false)) (some (.inr true)) 8 := by
  obtain ⟨M,S,B,L,E,g,t,w,hm,hd,hg,ht,h,hc'⟩ := candidate_chart hc
  refine ⟨M,S,B,L,E,g,t,w,hm,hd,hg,ht,h,chart_constraint hc' _ _ _ _ ?_ ?_ ?_ rfl rfl⟩
  · simp [coord]
  · simp only [coord,map_mul,map_ofNat]; norm_num
  · exact (_root_.map_ne_zero (algebraMap ℝ AlgClosureReal)).mpr hg

end Hermite19

namespace Hermite13

lemma restricted (hc : Candidate 13 13) :
    ∃ (M S B L E : ℝ[X]) (g w : ℝ), M.Monic ∧ M.natDegree = 6 ∧ g ≠ 0 ∧
      Rows ((X^2-1)^13*M+C g*H) S B L E w ∧
      RestrictedChart 13 weight (fun i => algebraMap ℝ AlgClosureReal (coord M g i))
        none (some (.inr false)) (some (.inr true)) 12 := by
  obtain ⟨M,S,B,L,E,g,w,hm,hd,hg,h,hc'⟩ := candidate_chart hc
  refine ⟨M,S,B,L,E,g,w,hm,hd,hg,h,chart_constraint hc' _ _ _ _ ?_ ?_ ?_ rfl rfl⟩
  · simp [coord]
  · simp only [coord,map_mul,map_ofNat]; norm_num
  · exact (_root_.map_ne_zero (algebraMap ℝ AlgClosureReal)).mpr hg

end Hermite13
end MF01
