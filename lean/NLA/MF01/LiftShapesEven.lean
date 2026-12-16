import NLA.MF01.LiftShapesFamilies

/-! With nonzero leading gap and γ=0, centering must have been trivial:
    the original endpoints already have midpoint zero. -/
open Polynomial
namespace MF01.LastGate.LiftShapes
variable {F : Type*} [Field F] [CharP F 13]
  {M S B L E : F[X]} {z γ : F}

lemma even (hm : M.Monic) (hd : M.natDegree=6)
    (r : FullRows (Balanced.frob z 0 M) S B L E) (hg : (gap z 0 M S).coeff 0≠0) :
    Even M := by
  have h := data hm hd r
  obtain ⟨hc,he,hl,hf⟩ := h.even_case hg
  have hs : shift M=0 := by
    rw [lam,Depressed.half,div_eq_zero_iff] at hl
    have hh := eq_zero_of_pow_eq_zero (hl.resolve_right two_unit13)
    apply mul_left_cancel₀ (two_unit13 (F:=F))
    linear_combination -hh
  have h1 := h.next
  rw [rev,hs,taylor_zero,coeff_reflect,revAt_le (by decide : 1≤6),
    show 6-1=5 by decide] at h1
  rw [rev,hs,taylor_zero,coeff_reflect,revAt_le (by decide : 3≤6),
    show 6-3=3 by decide] at hc
  rw [rev,hs,taylor_zero,coeff_reflect,revAt_le (by decide : 5≤6),
    show 6-5=1 by decide] at he
  rw [rev,hs,taylor_zero,coeff_reflect,coeff_reflect,coeff_reflect,
    revAt_le (by decide : 6≤6),revAt_le (by decide : 2≤6),revAt_le (by decide : 4≤6),
    Nat.sub_self,show 6-2=4 by decide,show 6-4=2 by decide] at hf
  refine ⟨M.coeff 4,M.coeff 2,M.coeff 0,?_,?_⟩
  · have ht := hm.coeff_natDegree
    rw [hd] at ht
    ext i
    simp only [coeff_add,coeff_X_pow,coeff_C_mul_X_pow,coeff_C]
    by_cases hi : i≤6
    · interval_cases i <;> norm_num [h1,hc,he,ht]
    rw [coeff_eq_zero_of_natDegree_lt (by omega : M.natDegree < i),
      if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega)]
    ring
  linear_combination 7*hf-(M.coeff 4^3+2*M.coeff 4*M.coeff 2)*(zero13 (F:=F))

theorem classify (hn : NoTheta F) (hpow : ∀ x : F, ∃ y : F, y^13=x)
    (r : Balanced.FrobRows z γ M) : γ=0 ∧ Families M := by
  have ht := gamma_zero hn r
  refine ⟨ht,?_⟩
  subst γ
  obtain ⟨S,B,L,E,h⟩ := r.rows
  by_cases hg : (gap z 0 M S).coeff 0=0
  · rcases static hpow r.monic r.degree h hg with hc|hq
    · exact .inl hc
    exact .inr (.inl hq)
  exact .inr (.inr (even r.monic r.degree h hg))

theorem classify_rows (hn : NoScaled F) (hpow : ∀ x : F, ∃ y : F, y^13=x)
    (hm : M.Monic) (hd : M.natDegree=6)
    (r : FullRows ((X^26-C (z^26))*M+C γ*X^13) S B L E) :
    γ=0 ∧ Families M :=
  classify (noTheta hn) hpow (z:=z) ⟨hm,hd,_,_,_,_,r⟩

end MF01.LastGate.LiftShapes
