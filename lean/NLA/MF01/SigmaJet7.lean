import NLA.MF01.SigmaCharts7
/-! Finite substitutions with two small parameters and a unit Y.
The order of coordinates in a triple is σ, w, Y. -/
namespace MF01.Whole7.SigmaJet
open Terms19 (Mon Point)
open PureChart

def keep (k : Bool) (i j : ℕ) : Bool :=
  if k then 42*i+j≤46 || i+2*j≤9 else 14*i+j≤44 || 2*i+j≤20

def Small {R : Type*} [CommRing R] (k : Bool) (s w : R) : Prop :=
  ∀ i j, keep k i j=false → s^i*w^j=0

structure Atom where
  i : ℕ
  j : ℕ
  l : ℕ
  v : ℤ
  deriving DecidableEq
abbrev Sum := List Atom

def put (k : Bool) (t : Atom) : Sum := if keep k t.i t.j then [t] else []
def timesAtom (p q : Atom) : Atom := ⟨p.i+q.i,p.j+q.j,p.l+q.l,p.v*q.v⟩
def timesOne (k : Bool) (p : Atom) (g : Sum) : Sum :=
  g.flatMap fun q => put k (timesAtom p q)
def times (k : Bool) (f g : Sum) : Sum :=
  f.flatMap fun p => timesOne k p g

def power (k : Bool) (g : Sum) : ℕ → Sum → Sum
  | 0,f => f
  | n+1,f => power k g n (times k f g)

structure Approx where
  a : Sum
  b : Sum
  c : Sum

def expandMon (k : Bool) (p : Approx) (m : Mon) (v : ℤ) : Sum :=
  let start := put k ⟨m.b,m.y,0,v⟩
  power k p.c m.a (power k p.b m.w (power k p.a m.z start))

def expand (k : Bool) (p : Approx) (f : Terms) : Sum :=
  f.flatMap fun t => expandMon k p t.1 t.2

variable {R : Type*} [CommRing R] (s w y : R)

def atomVal (t : Atom) := s^t.i*w^t.j*y^t.l*(t.v:R)
def total : Sum → R
  | [] => 0
  | t::ts => atomVal s w y t+total ts

lemma append (f g : Sum) : total s w y (f++g)=total s w y f+total s w y g := by
  induction f with
  | nil => simp [total]
  | cons t ts ih => simp [total,ih,add_assoc]

variable {s w} {k : Bool}

lemma put_val (h : Small k s w) (t : Atom) : total s w y (put k t)=atomVal s w y t := by
  unfold put
  split
  · simp [total]
  · rename_i hn
    simp only [Bool.not_eq_true] at hn
    rw [total,atomVal,h _ _ hn,zero_mul,zero_mul]

lemma timesOne_val (h : Small k s w) (p : Atom) (g : Sum) :
    total s w y (timesOne k p g)=atomVal s w y p*total s w y g := by
  induction g with
  | nil => simp [timesOne,total]
  | cons q qs ih =>
    rw [show timesOne k p (q::qs)=put k (timesAtom p q)++timesOne k p qs from rfl,
      append,put_val y h,ih,total]
    simp only [atomVal,timesAtom,pow_add,Int.cast_mul];ring

lemma times_val (h : Small k s w) (f g : Sum) :
    total s w y (times k f g)=total s w y f*total s w y g := by
  induction f with
  | nil => simp [times,total]
  | cons t ts ih =>
    rw [show times k (t::ts) g=timesOne k t g++times k ts g from rfl,
      append,timesOne_val y h,ih,total,add_mul]

lemma power_val (h : Small k s w) (g : Sum) (n : ℕ) (f : Sum) :
    total s w y (power k g n f)=total s w y f*(total s w y g)^n := by
  induction n generalizing f with
  | zero => simp [power]
  | succ n ih => rw [power,ih,times_val y h,mul_assoc,pow_succ']

def point (s w y : R) (p : Approx) : Point R :=
  ⟨w,total s w y p.a,total s w y p.b,total s w y p.c,s⟩

lemma expand_val (h : Small k s w) (p : Approx) (f : Terms) :
    total s w y (expand k p f)=eval (point s w y p) f := by
  induction f with
  | nil => rfl
  | cons t ts ih =>
    rw [show expand k p (t::ts)=expandMon k p t.1 t.2++expand k p ts from rfl,
      append,ih,eval,expandMon,power_val y h,power_val y h,power_val y h,put_val y h]
    simp only [atomVal,val,point,pow_zero]
    ring

end MF01.Whole7.SigmaJet
