import NLA.MF01.OuterInput
import NLA.MF01.OuterLift

/-! The interpolating polynomial can be replaced by X^13 modulo
the reduced upper factor. -/
open Polynomial IsLocalRing
namespace MF01.LastGate.ContactLift.Outer
variable {R : Type*} [CommRing R] {e : R}

lemma div_ten (he : e^3=0) : r8 e∣(X-1)^10 := by
  refine ⟨(X-1)^2-2*C e*(X-1)+6*C e^2,?_⟩
  have hc : (C e)^3=0 := by rw [← map_pow,he,map_zero]
  rw [r8]
  linear_combination (-16*(X-1)^7+12*C e*(X-1)^6)*hc

local instance : Fact (Nat.Prime 13) := ⟨by decide⟩

lemma replace_interp [CharP R 13] {H : R[X]} (he : e^3=0)
    (hx : X^12∣H) (hy : r8 e^2∣H-1) : X^6*r8 e∣X^13-H := by
  have hc : IsCoprime (X:R[X]) (X-1) := ⟨1,-1,by ring⟩
  have hh : IsCoprime ((X:R[X])^6) (r8 e) :=
    hc.pow.of_isCoprime_of_dvd_right (div_ten he)
  apply hh.mul_dvd
  · exact dvd_sub (pow_dvd_pow _ (by decide)) ((pow_dvd_pow X (by decide : 6≤12)).trans hx)
  have hq : r8 e∣X^13-1 := by
    rw [← one_pow (M:=R[X]) 13,← sub_pow_char (p:=13)]
    exact (div_ten he).trans (pow_dvd_pow _ (by decide))
  rw [← sub_sub_sub_cancel_right (X^13) H 1]
  exact dvd_sub hq ((dvd_pow_self _ (by decide : 2≠0)).trans hy)

lemma outside {F : Type*} [Field F] {t : F} (h0 : t≠0) (h1 : 1+t≠0) (i j : ℕ) :
    IsCoprime (X^i*(X-1)^j) (X+C t) := by
  have hu : IsUnit (0- -t) := by simpa using (isUnit_iff_ne_zero.mpr h0)
  have hv : IsUnit (1- -t) := by simpa using (isUnit_iff_ne_zero.mpr h1)
  have hx : IsCoprime X (X+C t) := by simpa using isCoprime_X_sub_C_of_isUnit_sub hu
  have hy : IsCoprime (X-1) (X+C t) := by simpa using isCoprime_X_sub_C_of_isUnit_sub hv
  exact hx.pow_left.mul_left hy.pow_left

variable {V : ValuationSubring AlgClosureReal} [CharP (ResidueField V) 13]
variable {φ : V →+* R} {a w r u : V} {c : IntegralUnit V 12 14} {A N : V[X]}
local notation "π" => residue V

noncomputable def major (a w : V) := X^6*Pair.ry a w
noncomputable def minor (s w : V) := X^3*smallRoot s w
noncomputable def firstGap (A H W N : V[X]) (u : V) :=
  A+C u*H-X^12*taylor (-1) N*W

omit [CharP (ResidueField V) 13] in
lemma big_square (h : Quarter.Layer c a w r u A N) :
    Pair.ry a w^2-Pair.qy a w=C (a^13)*taylor (-1) N := by
  rw [Pair.ry,Pair.qy,← taylor_pow,← map_sub,Local.sq8,h.residue,taylor_mul,taylor_C]

lemma get_first (h : Quarter.Layer c a w r u A N) :
    ∃ H W : V[X], c.S^2=major a w^2*W+C (a^13)*firstGap A H W N u ∧
      X^12∣H ∧ Pair.qy a w∣H-1 := by
  have hq := Pair.monic_qy a w
  have hi : (X:V[X])^12*Pair.qy a w≠1 := by
    intro he
    simpa using congrArg (eval 0) he
  have hc : IsCoprime (((X:V[X])^12).map π) ((Pair.qy a w).map π) := by
    rw [Polynomial.map_pow,Polynomial.map_X,Pair.qy0 h.small]
    exact coprime01.pow
  obtain ⟨H,W,he,hx,hy,-⟩ := Pair.join_mod c.ne (monic_X.pow 12) hq hi hc c.left h.factor
  refine ⟨H,W,?_,hx,hy⟩
  rw [h.value,map_mul] at he
  rw [major,firstGap]
  linear_combination h.gap+he-X^12*W*big_square h

end MF01.LastGate.ContactLift.Outer
