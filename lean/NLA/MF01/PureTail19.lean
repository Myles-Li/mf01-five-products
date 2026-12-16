import NLA.MF01.PureSeries19

/-! Short quotient certificates. No divisions in any of the polynomial
    identities checked below. -/

open Polynomial
namespace MF01.Hermite19.Pure.Series
open Terms19 Terms19.ColPack Terms19.ColPack.Expr

structure Tail where
  q3 : Expr 16
  q2 : Expr 18
  q1 : Expr 20
  e8 : Expr 22
  e7 : Expr 24
  J : Expr 18
  R : Expr 16
  S : Expr 24
  z3 : Expr 16
  z2 : Expr 18
  z1 : Expr 20
  z8 : Expr 22
  z7 : Expr 24
  zj : Expr 18
  zr : Expr 16
  zs : Expr 24

def Tail.ok (t : Tail) (a : Arrays) :=
  let b := a.h5
  let g := a.rows
  let q4 := g 7
  cert (minus (g 8) (@prod 2 14 (b 1) q4)) t.q3 t.z3 &&
  cert (minus (minus (g 9) (@prod 2 16 (b 1) t.q3)) (@prod 4 14 (b 2) q4)) t.q2 t.z2 &&
  cert (minus (minus (minus (g 10) (@prod 2 18 (b 1) t.q2)) (@prod 4 16 (b 2) t.q3))
    (@prod 6 14 (b 3) q4)) t.q1 t.z1 &&
  cert (minus (minus (minus (minus (g 11) (@prod 2 20 (b 1) t.q1)) (@prod 4 18 (b 2) t.q2))
    (@prod 6 16 (b 3) t.q3)) (@prod 8 14 (b 4) q4)) t.e8 t.z8 &&
  cert (minus (minus (minus (minus (g 12) (@prod 4 20 (b 2) t.q1)) (@prod 6 18 (b 3) t.q2))
    (@prod 8 16 (b 4) t.q3)) (@prod 10 14 (b 5) q4)) t.e7 t.z7 &&
  cert (scale 17 (b 9)) t.J t.zj &&
  cert (minus t.q3 (scale 10 (@prod 2 14 (b 1) q4))) t.R t.zr &&
  cert (minus t.e7 (@prod 2 22 (b 1) t.e8)) t.S t.zs

variable {F : Type*} [Field F] [CharP F 19] (p : Point F) {P : F[X]}

lemma Tail.sound {a : Arrays} {t : Tail} (ha : a.ok=true) (ht : t.ok a=true)
    (hf : describes p a.h P) (h : Equations P (applyAt p a.d)) :
    applyAt p t.J=0 ∧ applyAt p t.R=0 ∧ applyAt p t.S=0 := by
  obtain ⟨hb,hg⟩ := Arrays.sound p ha hf
  simp only [Tail.ok,Bool.and_eq_true] at ht
  obtain ⟨⟨⟨⟨⟨⟨⟨h3,h2⟩,h1⟩,h8⟩,h7⟩,hj⟩,hr⟩,hs⟩ := ht
  have v3 := cert_sound p h3
  have v2 := cert_sound p h2
  have v1 := cert_sound p h1
  have v8 := cert_sound p h8
  have v7 := cert_sound p h7
  have vj := cert_sound p hj
  have vr := cert_sound p hr
  have vs := cert_sound p hs
  unfold describes at hb
  simp (disch := decide) only [eval_minus,eval_prod,eval_scale,hb,hg,Nat.cast_ofNat]
    at v3 v2 v1 v8 v7 vj vr vs
  have he := h.tail
  simp only [tailRows,Nat.reduceSub] at he
  rw [← vj,h.fourth,zero_mul,← vs,← vr,← v7,← v8,← v1,← v2,← v3,he.2,sub_self]
  refine ⟨rfl,?_,rfl⟩
  have hm : (19:F)=0 := by exact_mod_cast CharP.cast_eq_zero F 19
  linear_combination -9*he.1 + (row P (applyAt p a.d) 8 -
    2*(P^5).coeff 1*row P (applyAt p a.d) 7)*hm

end MF01.Hermite19.Pure.Series
