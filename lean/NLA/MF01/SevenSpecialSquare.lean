import NLA.MF01.SevenSpecialEndpoint

/-! The exceptional shape has a simple root at 1, and the reflected
output is a literal square. This uses only the quadratic for the scale. -/
open Polynomial
namespace MF01.Seven
open LastGate Digits13.Form Special.Code
variable {F : Type*} [Field F] [CharP F 13] {a b : ℕ} {w : F}

noncomputable def cubicRoot (w : F) : F[X] :=
  1+C (7+7*w)*X+C (9+5*w)*X^2+C (2+11*w)*X^3

lemma root_value (h : w^2+3*w+1=0) : (cubicRoot w).eval 1≠0 := by
  intro he
  simp [cubicRoot] at he
  have hw : w=2 := by
    linear_combination 4*he-(7*w+6)*(zero13 (F:=F))
  rw [hw] at h
  apply two_unit13 (F:=F)
  linear_combination (zero13 (F:=F))-h

lemma ring_square {R : Type*} [CommRing R] (X w : R)
    (h : w^2+3*w+1=0) (he : (13:R)=0) :
    1+w*X+9*(w*X)^2+(w*X)^3+
      (w+8)*(w*X)^5+(12-7*w)*(w*X)^6+7*w*(w*X)^7=
      (1-X)*(1+(7+7*w)*X+(9+5*w)*X^2+(2+11*w)*X^3)^2 := by
  linear_combination
    (-40*X^2+(w-24)*X^3-109*X^4+
      (w^4+5*w^3-16*w^2+43*w-44)*X^5+
      (-7*w^5+33*w^4-92*w^3+243*w^2-637*w+1657)*X^6+
      (7*w^6-21*w^5+56*w^4-147*w^3+385*w^2-1008*w+2760)*X^7)*h+
    ((-w-1)*X+(2*w-1)*X^2+(-3*w-3)*X^3+(21*w+10)*X^4+
      (11*w+9)*X^5+(-320*w-125)*X^6+(-556*w-212)*X^7)*he

lemma series_square (h : w^2+3*w+1=0) :
    (series (w+8) (12-7*w) (7*w) oneList).comp (C w*X)=(1-X)*cubicRoot w^2 := by
  have ha : C w^2+3*C w+1=0 := by
    simpa only [map_add,map_pow,map_mul,map_one,map_zero,map_ofNat] using congrArg C h
  have he : (13:F[X])=0 := by
    simpa only [map_ofNat,map_zero] using congrArg (C : F →+* F[X]) (zero13 (F:=F))
  simp only [series_high,add_comp,mul_comp,pow_comp,one_comp,X_comp,C_comp,
    ofNat_comp,sub_comp,Nat.cast_ofNat,cubicRoot,map_add,map_mul,map_sub,map_ofNat]
  exact ring_square X (C w) ha he

omit [CharP F 13] in
lemma simple_right {M N : F[X]} (hm : M.eval 1≠0) (he : (1-X)*M^2=(1-X)^(b-13)*N)
    (hb : 14≤b) : b=14 := by
  by_contra hn
  have hx : (1-X:F[X])≠0 := by
    intro h
    simpa using congrArg (eval 0) h
  rw [show b-13=(b-14)+1 by omega,pow_succ' (1-X:F[X]) (b-14),mul_assoc] at he
  have hh := congrArg (eval 1) (mul_left_cancel₀ hx he)
  simp [zero_pow (show b-14≠0 by omega),hm] at hh

def SpecialSquare (r : Core F a b) : Prop :=
  b=14 ∧ r.d=1 ∧ r.θ=0 ∧ ∃ w : F, w^2+3*w+1=0 ∧
    r.top=(1-X)*cubicRoot w^2 ∧
    reflect 32 (universal r.d r.θ r.D)=((1-X)^7*cubicRoot w)^2

theorem Critical.square {r : Core F a b} (h : Critical r.top)
    (hu : r.top.natDegree=7) (hp : Covered a b) (hb : 14≤b) : SpecialSquare r := by
  obtain ⟨hd,ht,w,hq,he⟩ := h.exact_form hu hp hb
  rw [series_square hq] at he
  obtain ⟨M,-,-,hm⟩ := r.separate_shape hp hd
  rw [ht,map_zero,zero_mul,sub_zero] at hm
  refine ⟨simple_right (root_value hq) (he.trans hm) hb,hd,ht,w,hq,he.symm,?_⟩
  have : Fact (Nat.Prime 13) := ⟨by decide⟩
  have hc : (1-X:F[X])^13=1-X^13 := by rw [sub_pow_char (p:=13),one_pow]
  rw [rev_universal _ _ r.degree,hd,ht,one_pow,map_one,one_mul,map_zero,zero_mul,
    add_zero,← hc,← show r.top=reflect 9 r.D from rfl,← he]
  ring

end MF01.Seven
