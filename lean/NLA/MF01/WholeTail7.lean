import NLA.MF01.WholeCompare7
import NLA.MF01.RootFree19

open Polynomial
namespace MF01.Whole7
open Terms19 (Point)
open Hermite19

structure Data where
  p : Vec
  s : Vec
  b : Vec
  g : Vec
  j : Vec
  d : Vec
  e : Vec

namespace Data
variable (t : Data)

def top {K : Type*} [Field K] (x : Point K) : Prop :=
  t.s.length ≤ 17 ∧ atV x t.s 0 = 1 ∧
  t.g.take 17 = List.replicate 17 [] ∧
  t.b.length ≤ 9 ∧ atV x t.b 0 = 1 ∧ t.j.take 9 = List.replicate 9 []

def sqS := squareTest t.s t.p t.g 25
def sqB := squareTest t.b t.s t.j 9

def division :=
  Expr.fast 610 (layer t.g 20) (layer t.d 20) &&
  Expr.fast 610 (.add (layer t.g 21) (timesN (-1) (.mul (layer t.b 1) (layer t.d 20)))) (layer t.d 21) &&
  Expr.fast 610 (.add (.add (layer t.g 22) (timesN (-1) (.mul (layer t.b 1) (layer t.d 21)))) (timesN (-1) (.mul (layer t.b 2) (layer t.d 20)))) (layer t.d 22) &&
  Expr.fast 610 (.add (.add (.add (layer t.g 23) (timesN (-1) (.mul (layer t.b 1) (layer t.d 22)))) (timesN (-1) (.mul (layer t.b 2) (layer t.d 21)))) (timesN (-1) (.mul (layer t.b 3) (layer t.d 20)))) (layer t.d 23) &&
  Expr.fast 610 (.add (.add (.add (.add (layer t.g 24) (timesN (-1) (.mul (layer t.b 1) (layer t.d 23)))) (timesN (-1) (.mul (layer t.b 2) (layer t.d 22)))) (timesN (-1) (.mul (layer t.b 3) (layer t.d 21)))) (timesN (-1) (.mul (layer t.b 4) (layer t.d 20)))) (layer t.d 24) &&
  Expr.fast 610 (.add (.add (.add (.add (layer t.g 25) (timesN (-1) (.mul (layer t.b 2) (layer t.d 23)))) (timesN (-1) (.mul (layer t.b 3) (layer t.d 22)))) (timesN (-1) (.mul (layer t.b 4) (layer t.d 21)))) (timesN (-1) (.mul (layer t.b 5) (layer t.d 20)))) (layer t.d 25) &&
  Expr.fast 610 (.add (timesN 2 (layer t.d 21)) (timesN (-1) (.mul (layer t.b 1) (layer t.d 20)))) (layer t.e 21) &&
  Expr.fast 610 (.add (layer t.d 25) (timesN (-1) (.mul (layer t.b 1) (layer t.d 24)))) (layer t.e 25)

variable {K : Type*} [Field K] [CharZero K] (x : Point K)

omit [CharZero K] in
lemma division_sound (h : t.division = true)
    {b g : ℕ → K}
    (hb : ∀ i ≤ 5, b (8-i) = atV x t.b i)
    (hg : ∀ i ≤ 5, g (12-i) = atV x t.g (20+i))
    (ht : tailRows b g) : atV x t.e 21 = 0 ∧ atV x t.e 25 = 0 := by
  simp only [division,Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨h0,h1⟩,h2⟩,h3⟩,h4⟩,h5⟩,h6⟩,h7⟩ := h
  have r0 := (Expr.fast_sound x h0).symm
  have r1 := (Expr.fast_sound x h1).symm
  have r2 := (Expr.fast_sound x h2).symm
  have r3 := (Expr.fast_sound x h3).symm
  have r4 := (Expr.fast_sound x h4).symm
  have r5 := (Expr.fast_sound x h5).symm
  have r6 := (Expr.fast_sound x h6).symm
  have r7 := (Expr.fast_sound x h7).symm
  simp only [times_val,layer_val,Int.cast_neg,Int.cast_one,Int.cast_ofNat,
    Expr.atPoint,mul_neg_one,← sub_eq_add_neg] at r0 r1 r2 r3 r4 r5 r6 r7
  unfold tailRows at ht
  have hg0 := hg 0 (by decide)
  have hg1 := hg 1 (by decide)
  have hb1 := hb 1 (by decide)
  have hg2 := hg 2 (by decide)
  have hb2 := hb 2 (by decide)
  have hg3 := hg 3 (by decide)
  have hb3 := hb 3 (by decide)
  have hg4 := hg 4 (by decide)
  have hb4 := hb 4 (by decide)
  have hg5 := hg 5 (by decide)
  have hb5 := hb 5 (by decide)
  norm_num at hg0 hg1 hg2 hg3 hg4 hg5 hb1 hb2 hb3 hb4 hb5
  rw [hg0,hg1,hg2,hg3,hg4,hg5,hb1,hb2,hb3,hb4,hb5] at ht
  dsimp only at ht
  rw [← r0,← r1,← r2,← r3,← r4,← r5] at ht
  refine ⟨?_,?_⟩
  · rw [r6];linear_combination ht.1
  · rw [r7,ht.2,sub_self]

theorem roots {P S B L E : K[X]} (h : Six P S B L E)
    (hp : reflect 32 P = rev x t.p) (h0 : t.top x)
    (h1 : t.sqS = true) (h2 : t.sqB = true) :
    reflect 16 S = rev x t.s ∧ reflect 8 B = rev x t.b := by
  obtain ⟨sl,sh,gl,bl,bh,jl⟩ := h0
  have hs := identify x h1 h.degS h.topS (h.degG.trans_lt (by decide))
    hp sl sh (by decide) gl
  have hb := identify x h2 h.degB h.topB (h.degJ.trans_lt (by decide))
    hs bl bh (by decide) jl
  exact ⟨hs,hb⟩

theorem rows {P S B L E : K[X]} (h : Six P S B L E)
    (hp : reflect 32 P = rev x t.p) (h0 : t.top x)
    (h1 : t.sqS = true) (h2 : t.sqB = true) (ht : t.division = true) :
    atV x t.j 9 = 0 ∧ atV x t.g 17 = 0 ∧ atV x t.g 18 = 0 ∧ atV x t.g 19 = 0 ∧
    atV x t.e 21 = 0 ∧ atV x t.e 25 = 0 := by
  obtain ⟨hs,hb⟩ := t.roots x h hp h0 h1 h2
  have hg (i : ℕ) (hi : i ≤ 25) := compare_square x h1 h.degS hs hp i hi (by omega)
  have hj := compare_square x h2 h.degB hb hs 9 (by decide) (by decide)
  refine ⟨hj.symm.trans (coeff_eq_zero_of_natDegree_lt (h.degJ.trans_lt (by decide))),
    (hg 17 (by decide)).symm.trans (coeff_eq_zero_of_natDegree_lt (h.degG.trans_lt (by decide))),
    (hg 18 (by decide)).symm.trans (coeff_eq_zero_of_natDegree_lt (h.degG.trans_lt (by decide))),
    (hg 19 (by decide)).symm.trans (coeff_eq_zero_of_natDegree_lt (h.degG.trans_lt (by decide))),
    t.division_sound x ht ?_ ?_ (get_tail_rows h)⟩
  · intro i hi
    have hh := congrArg (fun f : K[X] => f.coeff i) hb
    rwa [coeff_reflect,revAt_le (by omega),coeff_rev] at hh
  · intro i hi
    rw [show 12-i = 16+16-(20+i) by omega]
    exact hg _ (by omega)

end Data
end MF01.Whole7
