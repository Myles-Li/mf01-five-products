import NLA.MF01.TripleScaled

/-! A derivative argument replaces the recurrence for the last
four square-root coefficients. -/
open Polynomial IsLocalRing
namespace MF01.LastGate.ContactLift.Ends.Triple
variable {F : Type*} [Field F] {P W : F[X]}

lemma euler_coeff (P : F[X]) (i : ℕ) :
    (X*derivative P).coeff i=P.coeff i*(i:F) := by
  cases i with
  | zero => simp
  | succ i => rw [coeff_X_mul,coeff_derivative,Nat.cast_succ]

lemma euler_degree (P : F[X]) : (X*derivative P).natDegree≤P.natDegree := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  rw [euler_coeff,coeff_eq_zero_of_natDegree_lt hi,zero_mul]

lemma four_min [CharP F 13] (hd : P.natDegree≤10) (hp : P.coeff 10=1)
    (hw : W≠0) (hh : X^13∣wr P W) : 4≤W.natDegree := by
  by_contra h
  have ht : X^14∣2*(X*derivative P*W)-P*(X*derivative W) := by
    rw [show 2*(X*derivative P*W)-P*(X*derivative W)=X*wr P W by rw [wr];ring,
      pow_succ']
    exact mul_dvd_mul_left _ hh
  have hc := X_pow_dvd_iff.mp ht (10+W.natDegree) (by omega)
  rw [coeff_sub,show (2:F[X])=C (2:F) by rw [map_ofNat],coeff_C_mul,
    coeff_mul_add_eq_of_natDegree_le ((euler_degree P).trans hd) le_rfl,
    coeff_mul_add_eq_of_natDegree_le hd (euler_degree W),euler_coeff,euler_coeff,hp,
    coeff_natDegree,Nat.cast_ofNat] at hc
  have he : ((20-W.natDegree:ℕ):F)=0 := by
    rw [Nat.cast_sub (by omega),Nat.cast_ofNat]
    apply mul_right_cancel₀ (leadingCoeff_ne_zero.mpr hw)
    linear_combination hc
  have hdv := (CharP.cast_eq_zero_iff F 13 _).mp he
  omega

section
variable {K : Type*} [Field K] {V : ValuationSubring K}
local notation "π" => residue V

lemma primitive {G : V[X]} (hn : G≠0) :
    ∃ (δ : V) (W : V[X]), δ≠0 ∧ G=C δ*W ∧ W.map π≠0 := by
  have hq : G.coeff G.natDegree≠0 := by rw [coeff_natDegree];exact leadingCoeff_ne_zero.mpr hn
  obtain ⟨δ,u,W,B,hd,hu,he,hb,hn'⟩ := scaled G 0 hq
  have hz := (mul_eq_zero.mp hb.symm).resolve_left (C_ne_zero.mpr hd)
  have hw : W.coeff G.natDegree=u := by
    apply mul_left_cancel₀ hd
    rw [← coeff_C_mul,← he,hu]
  refine ⟨δ,W,hd,he,?_⟩
  intro h
  have h0 : π u=0 := by rw [← hw,← coeff_map,h,coeff_zero]
  simp [hz,h,h0] at hn'

end

variable {V : ValuationSubring AlgClosureReal} [CharP (ResidueField V) 13]
local notation "π" => residue V
variable {c : IntegralUnit V 12 14} {f : Frame c} {g : Block f} {r : Roots g}

theorem Chart.factor (z : Chart r) :
    ∃ (δ : V) (W : V[X]), δ≠0 ∧ z.gap=C δ*W ∧ W.map π≠0 ∧
      4≤(W.map π).natDegree := by
  obtain ⟨δ,W,hd,he,hn⟩ := primitive z.gap_live
  have hh := z.contact
  rw [he] at hh
  have hx := Polynomial.map_dvd π (divide_wr (n:=13) hd monic_X hh)
  rw [Polynomial.map_pow,Polynomial.map_X,map_wr] at hx
  exact ⟨δ,W,hd,he,hn,four_min (natDegree_map_le.trans z.first.degree)
    (by rw [coeff_map,z.first.top,map_one]) hn hx⟩

end MF01.LastGate.ContactLift.Ends.Triple
