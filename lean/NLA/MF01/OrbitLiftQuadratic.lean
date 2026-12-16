import NLA.MF01.OrbitLiftMeter
import NLA.MF01.OrbitInput

/-! The two explicit roots of quadD at every point of the b-eliminant.
    Only the quadratic leading coefficient must be checked for invertibility. -/
open MF01.ParamCheck
namespace MF01.LastGate.Orbit.Lift
open Relations
variable {F : Type*} [Field F] {x d : F}

def lead (b c : F) := 6*b-4*c
def mid (b c : F) := 19*b^3-30*b*c-20*b^2*c-3*c^2

lemma diff (b c d u : F) :
    quadD b c d-quadD b c u=(d-u)*(lead b c*(d+u)+mid b c) := by
  unfold quadD numE numF delta lead mid
  ring

lemma lead_read (x : F) : Reads x leadR (lead x (val x C)) := by
  have h := ((read_x x).scale' 6).plus' ((lit x radix C).scale' (-4))
  norm_num only [Int.cast_neg,Int.cast_ofNat,neg_mul,← sub_eq_add_neg] at h
  exact h

lemma mid_read (x : F) : Reads x midR (mid x (val x C)) := by
  have y := read_x x
  have z := y.times' y
  have u := lit x radix C
  have h := (((z.times' y).scale' 19).plus' ((y.times' u).scale' (-30))).plus'
    (((z.times' u).scale' (-20)).plus' ((u.times' u).scale' (-3)))
  norm_num only [Int.cast_neg,Int.cast_ofNat] at h
  convert h using 1
  · rfl
  unfold mid
  ring

lemma nine_read (x : F) :
    Reads x ninthR (ninthC x (val x C) (val x D) (val x E) (val x F6)) := by
  have y := read_x x
  have z := y.times' y
  have u := lit x radix C
  have v := lit x radix D
  have e := lit x radix E
  have h1 := (((z.times' y).times' u).scale' (-5)).plus' ((z.times' e).scale' (-4))
  have h2 := (((y.times' u).times' v).scale' 5).plus' (((u.times' u).times' u).scale' 3)
  have h := sub_read (h1.plus' h2) ((u.times' (lit x radix F6)).plus' (v.times' e))
  norm_num only [Int.cast_neg,Int.cast_ofNat] at h
  convert h using 1
  · rfl
  unfold ninthC
  ring

variable [CharP F 13]

lemma lead_ne (hx : val x B=0) : lead x (val x C)≠0 := by
  have h := verified hx ((lead_read x).times' (lit x radix invLead)) okLead
  change _=val x [1] at h
  apply left_ne_zero_of_mul_eq_one
  simpa only [val,Int.cast_one,mul_zero,add_zero] using h

lemma sum_eq (hx : val x B=0) :
    mid x (val x C)+lead x (val x C)*(val x other+val x D)=0 :=
  verified hx ((mid_read x).plus' ((lead_read x).times'
    ((lit x radix other).plus' (lit x radix D)))) okSum

lemma root (hx : val x B=0) : quadD x (val x C) (val x D)=0 := by
  have he := verified hx (read_E x) okE
  have hf := verified hx (read_F x) okF
  have hn := verified hx (nine_read x) okNine
  change _=0 at he hf hn
  unfold quadD
  unfold ninthC at hn
  linear_combination delta x 1*hn-(4*x^2+val x D)*he-val x C*hf

lemma roots (hx : val x B=0) (hd : quadD x (val x C) d=0) :
    d=val x D ∨ d=val x other := by
  have he := diff x (val x C) d (val x D)
  rw [hd,root hx,sub_self] at he
  rcases mul_eq_zero.mp he.symm with h|h
  · exact .inl (sub_eq_zero.mp h)
  right
  apply mul_left_cancel₀ (lead_ne hx)
  linear_combination h-sum_eq hx

end MF01.LastGate.Orbit.Lift
