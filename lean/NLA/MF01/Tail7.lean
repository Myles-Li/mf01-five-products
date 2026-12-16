import NLA.MF01.Compare7
import NLA.MF01.RootFree19

open Polynomial
namespace MF01.Sat7
open Terms19 Terms19.Pack7 Hermite19

structure Data where
  p : Vec
  s : Vec
  b : Vec
  g : Vec
  j : Vec
  qs : Vec
  qb : Vec
  d : Vec
  e : Vec
  q : Vec

namespace Data
variable (t : Data)

def top : Prop :=
  t.s.length ≤ 17 ∧ t.s.getD 0 [] = [(unit,1)] ∧
  t.g.take 17 = List.replicate 17 [] ∧
  t.b.length ≤ 9 ∧ t.b.getD 0 [] = [(unit,1)] ∧ t.j.take 9 = List.replicate 9 []

def sqS := squareTest t.s t.p t.g t.qs 25
def sqB := squareTest t.b t.s t.j t.qb 9

def division :=
  checkMod (layer t.g 20) (layer t.d 20) (t.q.getD 0 []) &&
  checkMod (.plus (layer t.g 21) (timesN 6 (.prod (layer t.b 1) (layer t.d 20)))) (layer t.d 21) (t.q.getD 1 []) &&
  checkMod (.plus (.plus (layer t.g 22) (timesN 6 (.prod (layer t.b 1) (layer t.d 21)))) (timesN 6 (.prod (layer t.b 2) (layer t.d 20)))) (layer t.d 22) (t.q.getD 2 []) &&
  checkMod (.plus (.plus (.plus (layer t.g 23) (timesN 6 (.prod (layer t.b 1) (layer t.d 22)))) (timesN 6 (.prod (layer t.b 2) (layer t.d 21)))) (timesN 6 (.prod (layer t.b 3) (layer t.d 20)))) (layer t.d 23) (t.q.getD 3 []) &&
  checkMod (.plus (.plus (.plus (.plus (layer t.g 24) (timesN 6 (.prod (layer t.b 1) (layer t.d 23)))) (timesN 6 (.prod (layer t.b 2) (layer t.d 22)))) (timesN 6 (.prod (layer t.b 3) (layer t.d 21)))) (timesN 6 (.prod (layer t.b 4) (layer t.d 20)))) (layer t.d 24) (t.q.getD 4 []) &&
  checkMod (.plus (.plus (.plus (.plus (layer t.g 25) (timesN 6 (.prod (layer t.b 2) (layer t.d 23)))) (timesN 6 (.prod (layer t.b 3) (layer t.d 22)))) (timesN 6 (.prod (layer t.b 4) (layer t.d 21)))) (timesN 6 (.prod (layer t.b 5) (layer t.d 20)))) (layer t.d 25) (t.q.getD 5 []) &&
  checkMod (.plus (layer t.d 21) (timesN 3 (.prod (layer t.b 1) (layer t.d 20)))) (layer t.e 21) (t.q.getD 6 []) &&
  checkMod (.plus (layer t.d 25) (timesN 6 (.prod (layer t.b 1) (layer t.d 24)))) (layer t.e 25) (t.q.getD 7 [])

variable {K : Type*} [Field K] [CharP K 7] (x : Point K)

lemma division_sound (h : t.division = true)
    {b g : ℕ → K}
    (hb : ∀ i ≤ 5, b (8-i) = atV x t.b i)
    (hg : ∀ i ≤ 5, g (12-i) = atV x t.g (20+i))
    (ht : tailRows b g) : atV x t.e 21 = 0 ∧ atV x t.e 25 = 0 := by
  simp only [division,Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨h0,h1⟩,h2⟩,h3⟩,h4⟩,h5⟩,h6⟩,h7⟩ := h
  have r0 := (checkMod_sound x h0).symm
  have r1 := (checkMod_sound x h1).symm
  have r2 := (checkMod_sound x h2).symm
  have r3 := (checkMod_sound x h3).symm
  have r4 := (checkMod_sound x h4).symm
  have r5 := (checkMod_sound x h5).symm
  have r6 := (checkMod_sound x h6).symm
  have r7 := (checkMod_sound x h7).symm
  have h6' : (6:K) = -1 := by
    have h7' : (7:K)=0 := by exact_mod_cast CharP.cast_eq_zero K 7
    linear_combination h7'
  simp only [times_val,layer_val,show (↑(6:ℕ):K)= -1 by exact_mod_cast h6',
    show (↑(3:ℕ):K)= 3 by norm_num,Pack7.Expr.applyAt,mul_neg_one,← sub_eq_add_neg]
    at r0 r1 r2 r3 r4 r5 r6 r7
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
  · rw [r6]
    have h2 : (2:K) ≠ 0 := by
      exact_mod_cast (show ((2:ℕ):K) ≠ 0 from fun hh =>
        (by decide : ¬7 ∣ 2) ((CharP.cast_eq_zero_iff _ 7 _).mp hh))
    apply mul_left_cancel₀ h2
    linear_combination ht.1 + (atV x t.b 1 * atV x t.d 20) * h6'
  · rw [r7,ht.2,sub_self]

theorem roots {P S B L E : K[X]} (h : Six P S B L E)
    (hp : reflect 32 P = rev x t.p) (h0 : t.top)
    (h1 : t.sqS = true) (h2 : t.sqB = true) :
    reflect 16 S = rev x t.s ∧ reflect 8 B = rev x t.b := by
  obtain ⟨sl,sh,gl,bl,bh,jl⟩ := h0
  have hs := identify x h1 h.degS h.topS (h.degG.trans_lt (by decide))
    hp sl sh (by decide) gl
  have hb := identify x h2 h.degB h.topB (h.degJ.trans_lt (by decide))
    hs bl bh (by decide) jl
  exact ⟨hs,hb⟩

theorem rows {P S B L E : K[X]} (h : Six P S B L E)
    (hp : reflect 32 P = rev x t.p) (h0 : t.top)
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
end MF01.Sat7
