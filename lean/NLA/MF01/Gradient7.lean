import NLA.MF01.PureWeights7
import NLA.MF01.SquareDiff7

/-! Integer gradients give residue-field differences at integral base points. -/
open IsLocalRing
namespace MF01.Whole7.PureChart
open Terms19 (Mon Point)
open JetDifference (First)

def partials (p : Point ℤ) (m : Mon) : Point ℤ :=
  ⟨m.y*p.y^(m.y-1)*p.z^m.z*p.w^m.w*p.a^m.a*p.b^m.b,
    p.y^m.y*m.z*p.z^(m.z-1)*p.w^m.w*p.a^m.a*p.b^m.b,
    p.y^m.y*p.z^m.z*m.w*p.w^(m.w-1)*p.a^m.a*p.b^m.b,
    p.y^m.y*p.z^m.z*p.w^m.w*m.a*p.a^(m.a-1)*p.b^m.b,
    p.y^m.y*p.z^m.z*p.w^m.w*p.a^m.a*m.b*p.b^(m.b-1)⟩

def plusMul (p : Point ℤ) (v : ℤ) (q : Point ℤ) : Point ℤ :=
  ⟨p.y*v+q.y,p.z*v+q.z,p.w*v+q.w,p.a*v+q.a,p.b*v+q.b⟩

def gradient (p : Point ℤ) : Terms → Point ℤ
  | [] => ⟨0,0,0,0,0⟩
  | t::ts => plusMul (partials p t.1) t.2 (gradient p ts)

def reduce7 (p : Point ℤ) : Point ℤ := ⟨p.y%7,p.z%7,p.w%7,p.a%7,p.b%7⟩

def dot {F : Type*} [CommRing F] (j : Point ℤ) (v : Point F) :=
  j.y*v.y+j.z*v.z+j.w*v.w+j.a*v.a+j.b*v.b

variable {R : Type*} [CommRing R] [IsLocalRing R]
local notation "π" => residue R

structure Linear (d : R) (x y : Point R) (v : Point (ResidueField R)) : Prop where
  h1 : First d x.y y.y v.y
  h2 : First d x.z y.z v.z
  h3 : First d x.w y.w v.w
  h4 : First d x.a y.a v.a
  h5 : First d x.b y.b v.b

variable {d : R} {x y : Point R} {p : Point ℤ} {v : Point (ResidueField R)}

lemma diff_mon (hd : π d=0) (h : Linear d x y v)
    (hp : send π y = send (Int.castRingHom (ResidueField R)) p) (m : Mon) :
    First d (val x m) (val y m) (dot (partials p m) v) := by
  have he := ((((diff_pow hd h.h1 m.y).mul (diff_pow hd h.h2 m.z) hd).mul
    (diff_pow hd h.h3 m.w) hd).mul (diff_pow hd h.h4 m.a) hd).mul
      (diff_pow hd h.h5 m.b) hd
  simp only [send,Point.mk.injEq,Int.coe_castRingHom] at hp
  obtain ⟨e1,e2,e3,e4,e5⟩ := hp
  unfold val
  convert he using 1
  simp only [partials,dot,Int.cast_pow,Int.cast_mul,Int.cast_natCast,map_pow,map_mul,e1,e2,e3,e4,e5]
  ring

lemma diff_form (hd : π d=0) (h : Linear d x y v)
    (hp : send π y = send (Int.castRingHom (ResidueField R)) p) (f : Terms) :
    First d (eval x f) (eval y f) (dot (gradient p f) v) := by
  induction f with
  | nil => simpa [eval,gradient,dot] using First.const d (0:R)
  | cons t ts ih =>
    have he := ((diff_mon hd h hp t.1).mul (First.const d t.2) hd).add ih
    rw [eval,eval]
    convert he using 1
    rw [map_intCast]
    simp only [gradient,plusMul,dot,Int.cast_add,Int.cast_mul]
    ring

lemma diff_reduced [CharP (ResidueField R) 7] (hd : π d=0) (h : Linear d x y v)
    (hp : send π y = send (Int.castRingHom (ResidueField R)) p) (f : Terms) :
    First d (eval x f) (eval y f) (dot (reduce7 (gradient p f)) v) := by
  simpa only [reduce7,dot,mod7_cast] using diff_form hd h hp f

end MF01.Whole7.PureChart
