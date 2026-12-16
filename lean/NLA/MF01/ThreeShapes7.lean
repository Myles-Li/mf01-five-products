import NLA.MF01.Input7
import NLA.MF01.Sat7Collision
import NLA.MF01.CollisionOnly7

open Polynomial
namespace MF01.Sat7
open Terms19 Terms19.Pack7

variable {K : Type*} [Field K] [CharP K 7] {S B L E : K[X]}

lemma four_ne : (4:K) ≠ 0 := by
  exact_mod_cast (show ((4:ℕ):K) ≠ 0 from fun h =>
    (by decide : ¬7 ∣ 4) ((CharP.cast_eq_zero_iff _ 7 _).mp h))

lemma classC {b c d : K} (h : Six (header 0 0 b c d) S B L E) :
    c=0 ∧ (b=0 ∨ d=2*b^2) := by
  obtain ⟨_,h1,h2,_,h4,_⟩ := tabC.rows _ h (inputC b c d) tabCtop
    tabC_sqS tabC_sqB tabC_division
  by_cases hb : b=0
  · refine ⟨?_,.inl hb⟩
    simpa [atV,tabC,tabC_e,List.getD,pt,hb,Pack7.read,mon] using h4
  have hu : 4*b^7 ≠ 0 := mul_ne_zero four_ne (pow_ne_zero _ hb)
  norm_num [atV,tabC,tabC_g,List.getD,pt,Pack7.read,mon] at h1 h2
  refine ⟨(h1.resolve_right four_ne).resolve_left hb,.inr (mul_left_cancel₀ hu ?_)⟩
  linear_combination h2 - 2*b^9*(seven (K:=K))

lemma classD {c d : K} (h : Six (header 0 1 3 c d) S B L E) :
    c=4 ∧ d=2 := by
  let x := pt (0:K) c d
  obtain ⟨_,h1,h2,h3,h4,_⟩ := tabD.rows x h (inputD c d) tabDtop
    tabD_sqS tabD_sqB tabD_division
  have h7 := seven (K:=K)
  have hr : c^2+3*c*d+2*d+4 ≠ 0 := by
    intro he
    have ha : Pack7.read x feF0 = 0 := by
      norm_num [x,pt,feF0,Pack7.read,mon];linear_combination he
    have hb : Pack7.read x feF1 = 0 := by
      norm_num [x,pt,feF1,atV,tabD,tabD_g,List.getD,Pack7.read,mon] at h3 ⊢
      exact h3
    have hf := fe0sat x ha hb h4
    simp [x,pt,fe0goal,Pack7.read,mon] at hf
  norm_num [x,pt,atV,tabD,tabD_g,List.getD,Pack7.read,mon] at h1 h2
  have hu := mul_ne_zero four_ne hr
  refine ⟨mul_left_cancel₀ hu ?_,mul_left_cancel₀ hu ?_⟩
  · linear_combination h1 + (c^2*d-3*c^2-6*c*d+2*c-5*d-10)*h7
  · linear_combination h2 + (-2*c^2+c*d^2-4*c*d+d^2-5)*h7

omit [CharP K 7] in
lemma scale_header (z a b c d : K) :
    dil z 32 (header 0 a b c d) = header 0 (a*z) (b*z^2) (c*z^3) (d*z^4) := by
  have hh : (header 0 a b c d).natDegree ≤ 32 := by dsimp [header];compute_degree!
  ext i
  have part (x : K) (j : ℕ) :
      (if i=j then x else 0) * z^(32-i) = (if i=j then x*z^(32-j) else 0) := by
    by_cases h : i=j <;> simp [h]
  rw [dil_coeff z hh]
  simp only [header,zero_pow (by decide : 7 ≠ 0),zero_mul,map_zero,add_zero,
    coeff_add,coeff_C_mul_X_pow,coeff_X_pow,add_mul,part,Nat.reduceSub,pow_one,pow_zero,mul_one]

theorem collision {a b c d : K} (h : Six (header 0 a b c d) S B L E) :
    (a=0 ∧ c=0 ∧ (b=0 ∨ d=2*b^2)) ∨
    (a≠0 ∧ b=3*a^2 ∧ c=4*a^3 ∧ d=2*a^4) := by
  by_cases ha : a=0
  · rw [ha] at h
    exact .inl ⟨ha,classC h⟩
  have hb := (first h).resolve_left ha
  have h' := h.dilate a⁻¹
  rw [scale_header,mul_inv_cancel₀ ha,hb,inv_pow,inv_pow,inv_pow,
    show 3*a^2*(a^2)⁻¹=3 by rw [mul_assoc,mul_inv_cancel₀ (pow_ne_zero _ ha),mul_one]] at h'
  obtain ⟨hc,hd⟩ := classD h'
  rw [← div_eq_mul_inv] at hc hd
  exact .inr ⟨ha,hb,(div_eq_iff (pow_ne_zero _ ha)).mp hc,(div_eq_iff (pow_ne_zero _ ha)).mp hd⟩

end MF01.Sat7

namespace MF01.Hermite7
open IsLocalRing
variable {V : ValuationSubring Hermite19.K}
local notation "π" => residue V

/-- All three surviving types have nonvanishing constant term.
In the two square types the coefficient of X also vanishes exactly
when the coefficient of X³ does. -/
def Shapes (y : Input V) : Prop :=
  (π y.r=0 ∧ π y.s=0 ∧ π y.t=0 ∧ π y.g≠0) ∨
  (π y.r=0 ∧ π y.s≠0 ∧ π y.t=0 ∧ π y.g=2*(π y.s)^2) ∨
  (π y.r≠0 ∧ π y.s=3*(π y.r)^2 ∧ π y.t=4*(π y.r)^3 ∧ π y.g=2*(π y.r)^4)

theorem three_shapes (h : Candidate 8 21) :
    ∃ U : ValuationSubring Hermite19.K, CharP (ResidueField U) 7 ∧
      ∃ y : Input U, residue U y.z = 0 ∧ Shapes y := by
  obtain ⟨U,hU,y,hz,hn⟩ := collision_only h
  have hr := y.reduced
  rw [hz,add_zero,mul_zero,mul_zero,mul_zero,add_zero,add_zero,add_zero] at hr
  refine ⟨U,hU,y,hz,?_⟩
  rcases Sat7.collision hr with ⟨h1,h3,h2⟩|h4
  · by_cases hs : residue U y.s=0
    · refine .inl ⟨h1,hs,h3,?_⟩
      intro he
      simp [h1,hs,h3,he] at hn
    · exact .inr (.inl ⟨h1,hs,h3,h2.resolve_left hs⟩)
  · exact .inr (.inr h4)

end MF01.Hermite7
