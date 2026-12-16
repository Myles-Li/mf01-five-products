import NLA.MF01.SepFactor
import NLA.MF01.Translation
import NLA.MF01.Chart19Classification

/-! Consequences for the original normalized endpoint coordinates. -/

open Polynomial IsLocalRing

namespace MF01.Hermite19

open Terms19.Packed.Sep

variable {F : Type*} [Field F] [CharP F 19] {m S B L E : F[X]}

theorem separate_quartic {τ b : F} (hτ : τ ≠ 0) (hm : m.Monic) (hd : m.natDegree = 4)
    (h : Six (X^9*(X^19-C (τ^19))*m+C b*X^19) S B L E) :
    b = 0 ∧ ∃ c : F, m = X*(X-C τ)*(X-C c)^2 ∧
      (c = 0 ∨ quintic τ c = 0) := by
  let x : Terms19.Point F := ⟨m.coeff 3,m.coeff 2,m.coeff 1,m.coeff 0,b⟩
  have hq : m = quartic x := by
    have h4 : m.coeff 4 = 1 := by rw [← hd,coeff_natDegree,hm.leadingCoeff]
    ext i
    dsimp [x,quartic]
    rw [coeff_add,coeff_add,coeff_add,coeff_add,coeff_X_pow,coeff_C_mul_X_pow,
      coeff_C_mul_X_pow,coeff_C_mul_X,coeff_C]
    by_cases hi : i ≤ 4
    · have : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 := by omega
      rcases this with rfl|rfl|rfl|rfl|rfl <;> norm_num [h4]
    · rw [coeff_eq_zero_of_natDegree_lt (by omega),if_neg (by omega),if_neg (by omega),
        if_neg (by omega),if_neg (by omega),if_neg (by omega)]
      ring
  rw [hq] at h ⊢
  exact factor x hτ h

theorem separate_chart {z b : F} (hz : z ≠ 0) (hm : m.Monic) (hd : m.natDegree = 4)
    (h : Six ((X+C z)^9*(X^19-C (z^19))*m+C (b*9)*X^19) S B L E) :
    b = 0 ∧ ∃ c : F, taylor (-z) m = X*(X-C (2*z))*(X-C c)^2 ∧
      (c = 0 ∨ quintic (2*z) c = 0) := by
  have : Fact (Nat.Prime 19) := ⟨by decide⟩
  have h2 : (2:F) ≠ 0 := by exact_mod_cast (cast19_ne (F:=F) 2 (by decide))
  have h9 : (9:F) ≠ 0 := by exact_mod_cast (cast19_ne (F:=F) 9 (by decide))
  have hh := (h.translate (-z)).shift (b*9*z^19)
  have ht : taylor (-z) ((X+C z)^9*(X^19-C (z^19))*m+C (b*9)*X^19) + C (b*9*z^19) =
      X^9*(X^19-C ((2*z)^19))*taylor (-z) m + C (b*9)*X^19 := by
    simp only [map_add,map_sub,taylor_mul,taylor_pow,taylor_C,taylor_X,map_neg]
    rw [show X + -C z = X-C z by ring,sub_add_cancel,sub_pow_char (p:=19),← map_pow C,
        show 2*z=z+z by ring,add_pow_char (p:=19),map_add,map_mul C (b*9)]
    ring
  rw [ht] at hh
  have hmt : (taylor (-z) m).Monic := by
    rw [Monic,leadingCoeff_taylor]
    exact hm
  obtain ⟨hb,hc⟩ := separate_quartic (mul_ne_zero h2 hz) hmt
    (by rw [natDegree_taylor,hd]) hh
  exact ⟨(mul_eq_zero.mp hb).resolve_right h9,hc⟩

/-- The classification of every separated residue solution, together with
the previous theorem for collisions with zero cubic term. -/
theorem two_charts (hc : Candidate 9 19) :
    ∃ V : ValuationSubring K, CharP (ResidueField V) 19 ∧
    ∃ (z a b : ResidueField V) (m : (ResidueField V)[X]),
      m.Monic ∧ m.natDegree = 4 ∧ (z = 0 ∨ a = 0) ∧
      (z = 0 → m = X^4 → a = 0 ∧ b ≠ 0) ∧
      (z = 0 → m.coeff 3 = 0 → a = 0 ∧ m.coeff 1 = 0 ∧ (b = 0 ∨ m = X^4) ∧
        Terms19.evenFactor (m.coeff 2) (m.coeff 0) = 0) ∧
      (z ≠ 0 → b = 0 ∧ ∃ c, taylor (-z) m = X*(X-C (2*z))*(X-C c)^2 ∧
        (c = 0 ∨ quintic (2*z) c = 0)) ∧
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
  refine ⟨V,hp,z,a,b,m,hm,hd,ha,hn,?_,?_,root_free h⟩
  · intro hz hx
    subst z
    exact zero_cubic_collision hm hd hx a b (root_free h)
  · intro hz
    have he := ha.resolve_left hz
    rw [he,zero_mul,map_zero,zero_mul,add_zero] at h
    exact separate_chart hz hm hd h

end MF01.Hermite19
