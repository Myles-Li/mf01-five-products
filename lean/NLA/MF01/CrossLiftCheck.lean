import NLA.MF01.CrossLiftTables

open Polynomial
namespace MF01.LastGate.CrossLift
open Digits13 Digits13.Form

structure Model where
  d : Tables
  b : Tables
  m : Tables
  v : Tables
  k : Tables

namespace Model
variable (u : Model)
def p := read (cf u.b) (cf u.v)
def q := read (cf u.b) (cf u.k)
def h := det u.p u.q
def a := quad (cf u.b) (cf u.m) (one u.p u.q)
def l := quad (cf u.b) (cf u.m) (two u.p u.q)

variable {F : Type*} [Field F] [CharP F 13] {r z α β : F} {D B T J : F[X]}

structure Vanish (x y : F) : Prop where
  dep : ev x y 0 u.h=0
  fst : ev x y 0 u.a.1=0
  snd : ev x y 0 u.a.2=0
  fst' : ev x y 0 u.l.1=0
  snd' : ev x y 0 u.l.2=0

lemma vanish {c₁ c₂ c₃ : Box} {i j m : ℕ}
    (hD : D=poly r (z^2) u.d) (hB : B=poly r (z^2) u.b)
    (hm : test c₁ i (stk u.d^2-stk u.m)=true)
    (hv : test c₂ j (stk u.d^11-stk u.v)=true)
    (hk : test c₃ m (wForm*stk u.m-stk u.k)=true)
    (hg : Necessary z D B α β T J) (hz : z≠0)
    (hd : D.natDegree≤3) (hb : B.natDegree≤8) (ht : B.coeff 8=1) : u.Vanish r (z^2) := by
  obtain ⟨hh,ha,hl⟩ := hg.obstruct hz hd hb ht
  rw [hB,hD,stk_pow r (z^2) hv,stk_pow r (z^2) hm,stk_mul_w r (z^2) hk] at hh ha hl
  simp only [quad,one,two,comb,det,read,poly_coeff,Prod.mk.injEq] at hh ha hl
  have et : ev r (z^2) 0 2=2 := ev_num _ _ _ 2
  constructor <;> simp only [a,l,h,p,q,det,quad,one,two,comb,read,
    ev_add,ev_sub,ev_mul,et]
  · exact hh
  · exact ha.1
  · exact ha.2
  · exact hl.1
  exact hl.2

end Model
end MF01.LastGate.CrossLift
