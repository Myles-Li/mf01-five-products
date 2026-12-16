import NLA.MF01.OrdinaryPoly
import Mathlib.Tactic.LinearCombination

open Polynomial
namespace MF01.Ordinary19

abbrev Column := U × U × U × U × U

structure Witness where
  q : V
  l : V
  e : V

def Witness.ok (v : Witness) (b : V) (i j k : ℕ) :=
  v.l.length ≤ 8 && v.e.length ≤ 8 &&
  same (mono i j k) (BiPoly.add (BiPoly.add (BiPoly.mul sqRoot v.q) (BiPoly.mul b v.l)) v.e)

def Witness.col (v : Witness) (b : V) : Column :=
  (v.l.getD 7 [],v.l.getD 6 [],v.l.getD 5 [],
    ZPoly.add (ZPoly.scale 2 (v.l.getD 3 []))
      (ZPoly.scale (-1) (ZPoly.mul (b.getD 7 []) (v.l.getD 4 []))),v.e.getD 7 [])

def pair (m n : Column) : U := ZPoly.add (ZPoly.add (ZPoly.add (ZPoly.add
    (ZPoly.mul m.1 n.1) (ZPoly.mul m.2.1 n.2.1)) (ZPoly.mul m.2.2.1 n.2.2.1))
    (ZPoly.mul m.2.2.2.1 n.2.2.2.1)) (ZPoly.mul m.2.2.2.2 n.2.2.2.2)

def dotCheck (w m : Column) (q : U) (i : ℤ) :=
  nz (ZPoly.add (pair w m) (ZPoly.add (ZPoly.mul quint q) [-i]))

variable {F : Type*} [Field F] (c : F)

def TestColumn (S B W : F[X]) (m : Column) :=
  Tests S B W (val c m.1) (val c m.2.1) (val c m.2.2.1) (val c m.2.2.2.1) (val c m.2.2.2.2)

lemma pair_eq (w m : Column) :
    val c (pair w m) =
      (val c w.1)*(val c m.1) +
      (val c w.2.1)*(val c m.2.1) +
      (val c w.2.2.1)*(val c m.2.2.1) +
      (val c w.2.2.2.1)*(val c m.2.2.2.1) +
      (val c w.2.2.2.2)*(val c m.2.2.2.2) := by
  simp only [pair,val_add,val_mul]

lemma weighted_zero {S B W0 W1 W2 W3 W4 : F[X]} {m n o p q : Column}
    (t0 : TestColumn c S B W0 m)
    (t1 : TestColumn c S B W1 n)
    (t2 : TestColumn c S B W2 o)
    (t3 : TestColumn c S B W3 p)
    (t4 : TestColumn c S B W4 q)
    (x0 x1 x2 x3 x4 : F)
    (h : FirstOrder S B (C x0*W0 + C x1*W1 + C x2*W2 + C x3*W3 + C x4*W4))
    (hs : S.natDegree = 16) (hb : B.natDegree = 8) (ht : B.coeff 8 = 1)
    (w : Column) :
    x0 * val c (pair w m) +
      x1 * val c (pair w n) +
      x2 * val c (pair w o) +
      x3 * val c (pair w p) +
      x4 * val c (pair w q) = 0 := by
  unfold TestColumn at t0 t1 t2 t3 t4
  have test := ((((t0.scale x0).add (t1.scale x1)).add (t2.scale x2)).add
    (t3.scale x3)).add (t4.scale x4)
  obtain ⟨h0,h1,h2,h3,h4⟩ := test.must_vanish h hs hb ht
  simp only [pair_eq]
  linear_combination (val c w.1)*h0 +
    (val c w.2.1)*h1 +
    (val c w.2.2.1)*h2 +
    (val c w.2.2.2.1)*h3 +
    (val c w.2.2.2.2)*h4

variable [CharP F 19]

theorem Witness.sound {v : Witness} {b : V} {i j k : ℕ} (h : v.ok b i j k = true) :
    TestColumn c (pol c sqRoot) (pol c b) (X^i*(X-1)^j*(X-C c)^k) (v.col b) := by
  simp only [ok,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨hl,he⟩,hs⟩ := h
  have hw := same_sound c hs
  rw [pol_mono,pol_add,pol_add,pol_mul,pol_mul] at hw
  refine ⟨pol c v.q,pol c v.l,pol c v.e,hw,pol_bound c hl,pol_bound c he,
    pol_coeff c _ _,pol_coeff c _ _,pol_coeff c _ _,?_,pol_coeff c _ _⟩
  dsimp [col]
  rw [pol_coeff,pol_coeff,pol_coeff,val_add,val_scale,val_scale,val_mul]
  norm_num
  ring

lemma dotCheck_sound (hc : val c quint = 0) {w m : Column} {q : U} {i : ℤ}
    (h : dotCheck w m q i = true) : val c (pair w m) = (i:F) := by
  have hr := nz_sound c h
  rw [val_add,val_add,val_mul,hc,zero_mul,zero_add,val,val,mul_zero,add_zero,
    Int.cast_neg,← sub_eq_add_neg,sub_eq_zero] at hr
  exact hr

end MF01.Ordinary19
