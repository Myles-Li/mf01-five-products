import NLA.MF01.ColAux
import Mathlib.Tactic.LinearCombination

namespace MF01.Terms19.ColPack.Cross
open Expr

def relation (x : Point K) [Field K] := x.y*(x.z-5*x.y^2)-2*x.w
def second (x : Point K) [Field K] := 4*x.a-(x.z-5*x.y^2)^2+x.y*relation x

variable {F : Type*} [Field F] (x : Point F)

lemma xp_val (n : ℕ) : applyAt x (xp n)=x.y^n := by simp [xp,applyAt,read,mon]

variable [CharP F 19]

lemma ell_val : applyAt x ell = relation x := by
  have h := cert_sound x (show cert ell (data 3
    [(⟨3,0,0,0,0⟩,14),(⟨1,1,0,0,0⟩,1),(⟨0,0,1,0,0⟩,17)]) (data 3 []) = true by decide +kernel)
  have hn : (19:F)=0 := by exact_mod_cast CharP.cast_eq_zero F 19
  rw [h]
  norm_num [applyAt,read,mon,relation]
  linear_combination (x.y^3+x.w)*hn

lemma cue_val : applyAt x cue = second x := by
  have h := cert_sound x (show cert cue (data 4
    [(⟨4,0,0,0,0⟩,8),(⟨2,1,0,0,0⟩,11),(⟨1,0,1,0,0⟩,17),
     (⟨0,2,0,0,0⟩,18),(⟨0,0,0,1,0⟩,4)]) (data 4 []) = true by decide +kernel)
  have hn : (19:F)=0 := by exact_mod_cast CharP.cast_eq_zero F 19
  rw [h]
  norm_num [applyAt,read,mon,relation,second]
  linear_combination (2*x.y^4+x.y*x.w+x.z^2)*hn

lemma jot_val :
    applyAt x jot = x.b + 5*(x.z-5*x.y^2)*relation x + 7*x.y*second x := by
  have h := cert_sound x (show cert jot (data 5
    [(⟨5,0,0,0,0⟩,10),(⟨3,1,0,0,0⟩,8),(⟨2,0,1,0,0⟩,17),
     (⟨1,2,0,0,0⟩,17),(⟨1,0,0,1,0⟩,9),(⟨0,1,1,0,0⟩,9),(⟨0,0,0,0,1⟩,1)])
    (data 5 []) = true by decide +kernel)
  have hn : (19:F)=0 := by exact_mod_cast CharP.cast_eq_zero F 19
  rw [h]
  norm_num [applyAt,read,mon,relation,second]
  linear_combination (5*x.y^5-x.y^3*x.z-x.y^2*x.w+x.y*x.z^2-x.y*x.a+x.z*x.w)*hn

lemma jot_power : applyAt x goal = x.y^33 * (applyAt x jot)^7 := by
  rw [← cert_sound x goalOk,applyAt,xp_val,← cert_sound x jot7Ok,applyAt,
      ← cert_sound x jot3Ok,applyAt,← cert_sound x jot4Ok,applyAt,
      ← cert_sound x jot2Ok,applyAt]
  ring

lemma ell_power : applyAt x ell6 = (applyAt x ell)^6 := by
  rw [← cert_sound x ell6Ok,applyAt,← cert_sound x ell3Ok,applyAt,
      ← cert_sound x ell2Ok,applyAt]
  ring

lemma cue_power : applyAt x cue3 = (applyAt x cue)^3 := by
  rw [← cert_sound x cue3Ok,applyAt,← cert_sound x cue2Ok,applyAt]
  ring

theorem vanish (hx : x.y ≠ 0)
    (h0 : applyAt x p0=0)
    (h1 : applyAt x p1=0)
    (h2 : applyAt x p2=0)
    (h3 : applyAt x p3=0)
    (h4 : applyAt x p4=0)
    (h5 : applyAt x p5=0)
    (h6 : applyAt x p6=0)
    (h7 : applyAt x p7=0)
    (h8 : applyAt x p8=0)
    (h9 : applyAt x p9=0)
    (h10 : applyAt x p10=0) :
    relation x=0 ∧ second x=0 ∧ x.b=0 := by
  have hj := cert_sound x checked
  rw [jot_power] at hj
  simp only [lhs,applyAt,h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,zero_mul,add_zero] at hj
  have hj' : applyAt x jot=0 := by
    by_contra hn
    exact mul_ne_zero (pow_ne_zero 33 hx) (pow_ne_zero 7 hn) hj.symm
  have hl := cert_sound x ellFinalOk
  have hq := cert_sound x cueFinalOk
  rw [applyAt,xp_val,ell_power,ell_val] at hl
  rw [applyAt,xp_val,cue_power,cue_val] at hq
  simp only [ellSum,cueSum,applyAt,h0,h1,h2,h3,h4,h5,h6,h7,h8,hj',zero_mul,add_zero] at hl hq
  have hy : relation x=0 := by
    by_contra hn
    exact mul_ne_zero (pow_ne_zero 24 hx) (pow_ne_zero 6 hn) hl.symm
  have hz : second x=0 := by
    by_contra hn
    exact mul_ne_zero (pow_ne_zero 30 hx) (pow_ne_zero 3 hn) hq.symm
  rw [jot_val,hy,hz,mul_zero,mul_zero,add_zero,add_zero] at hj'
  exact ⟨hy,hz,hj'⟩

end MF01.Terms19.ColPack.Cross
