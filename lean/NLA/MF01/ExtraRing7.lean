import NLA.MF01.Local7
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-! A small truncation ring for the additional separated point.
The presentation works over arbitrary commutative rings with the given
nilpotence relations; in particular the coefficient seven is retained. -/
namespace MF01.Extra7

variable {R : Type*} [CommRing R]

structure Point (R : Type*) [CommRing R] where
  u : R
  w : R
  v : R
  g : R
  u8 : u^8=0
  uw : u^4*w=0
  uw2 : u*w^2=0
  w3 : w^3=0
  uv : u*v=0
  ug : u*g=0
  wv : w*v=0
  wg : w*g=0
  v2 : v*v=0
  vg : v*g=0
  g2 : g*g=0
  seven : (7:R)*7=0
  su : 7*u=0
  sw : 7*w=0
  sv : 7*v=0
  sg : 7*g=0

abbrev Z := List ℤ
def val (u : R) : Z → R
  | [] => 0
  | a::as => (a:R)+u*val u as

lemma val_add (u : R) (a b : Z) :
    val u (ZPoly.add a b) = val u a + val u b := by
  induction a generalizing b with
  | nil => simp [ZPoly.add,val]
  | cons x xs ih =>
    cases b with
    | nil => simp [ZPoly.add,val]
    | cons y ys => simp only [ZPoly.add,val,Int.cast_add,ih];ring

lemma val_scale (u : R) (a : ℤ) (b : Z) :
    val u (ZPoly.scale a b) = (a:R)*val u b := by
  induction b with
  | nil => simp [ZPoly.scale,val]
  | cons y ys ih =>
    rw [show ZPoly.scale a (y::ys) = a*y :: ZPoly.scale a ys from rfl,val,val,ih,Int.cast_mul]
    ring

lemma val_mul (u : R) (a b : Z) :
    val u (ZPoly.mul a b) = val u a * val u b := by
  induction a with
  | nil => simp [ZPoly.mul,val]
  | cons x xs ih =>
    rw [ZPoly.mul,val_add,val_scale,val,val,ih,Int.cast_zero];ring

def ct (a : Z) := a.headD 0

lemma kill {x u : R} (hx : u*x = 0) (a : Z) :
    x*val u a = x*(ct a:R) := by
  cases a with
  | nil => simp [val,ct]
  | cons y ys =>
    rw [val,mul_add,← mul_assoc,mul_comm x u,hx,zero_mul,add_zero]
    rfl

structure J where
  a : Z
  b : Z
  c : ℤ
  e : ℤ
  f : ℤ

def J.eval (p : Point R) (x : J) :=
  val p.u x.a + p.w*val p.u x.b + p.w^2*(x.c:R) + p.v*(x.e:R) + p.g*(x.f:R)

def J.plus (x y : J) : J :=
  ⟨ZPoly.add x.a y.a,ZPoly.add x.b y.b,x.c+y.c,x.e+y.e,x.f+y.f⟩

def J.prod (x y : J) : J :=
  ⟨ZPoly.mul x.a y.a,ZPoly.add (ZPoly.mul x.a y.b) (ZPoly.mul x.b y.a),
    ct x.a*y.c+ct x.b*ct y.b+x.c*ct y.a,
    ct x.a*y.e+x.e*ct y.a,ct x.a*y.f+x.f*ct y.a⟩

def J.neg (x : J) : J := ⟨ZPoly.scale (-1) x.a,ZPoly.scale (-1) x.b,-x.c,-x.e,-x.f⟩
def J.num (n : ℤ) : J := ⟨[n],[],0,0,0⟩

variable (p : Point R)

lemma J.eval_plus (x y : J) : (x.plus y).eval p = x.eval p + y.eval p := by
  simp only [eval,plus,val_add,Int.cast_add];ring

lemma J.eval_neg (x : J) : x.neg.eval p = -x.eval p := by
  simp only [eval,neg,val_scale,Int.cast_neg,Int.cast_one];ring

lemma J.eval_num (n : ℤ) : (num n).eval p = (n:R) := by simp [num,eval,val]

lemma J.eval_prod (x y : J) : (x.prod y).eval p = x.eval p * y.eval p := by
  simp only [eval,prod,val_add,val_mul,Int.cast_mul,Int.cast_add]
  have hb : p.w^2 * (val p.u x.b * val p.u y.b) = p.w^2 * ((ct x.b:R)*ct y.b) := by
    rw [← mul_assoc,kill p.uw2,mul_right_comm,kill p.uw2,mul_right_comm,mul_assoc]
  linear_combination
    -hb - (y.c:R) * (kill p.uw2 x.a) - (x.c:R) * (kill p.uw2 y.a)
    - (y.e:R) * (kill p.uv x.a) - (x.e:R) * (kill p.uv y.a)
    - (y.f:R) * (kill p.ug x.a) - (x.f:R) * (kill p.ug y.a)
    - (val p.u x.b*y.c+x.c*val p.u y.b+p.w*x.c*y.c) * p.w3
    - (val p.u x.b*y.e+x.e*val p.u y.b+p.w*(x.c*y.e+x.e*y.c)) * p.wv
    - (val p.u x.b*y.f+x.f*val p.u y.b+p.w*(x.c*y.f+x.f*y.c)) * p.wg
    - ((x.e:R)*y.e) * p.v2 - ((x.e:R)*y.f+(x.f:R)*y.e) * p.vg - ((x.f:R)*y.f) * p.g2

def cut : ℕ → Z → Bool
  | 0,_ => true
  | _+1,[] => true
  | n+1,x::xs => x%7 == 0 && cut n xs

lemma cast_vanish {x : ℤ} {z : R} (hz : 7*z=0) (h : x%7=0) : z*(x:R)=0 := by
  obtain ⟨k,hk⟩ := Int.dvd_of_emod_eq_zero h
  rw [hk,Int.cast_mul,Int.cast_ofNat,← mul_assoc,mul_comm z,hz,zero_mul]

lemma cut_zero {u z : R} {n : ℕ} {xs : Z} (hz : 7*z=0)
    (hu : u^n*z=0) (h : cut n xs = true) : z*val u xs=0 := by
  induction n generalizing z xs with
  | zero => rw [pow_zero,one_mul] at hu;rw [hu,zero_mul]
  | succ n ih =>
    cases xs with
    | nil => simp [val]
    | cons x xs =>
      simp only [cut,Bool.and_eq_true,beq_iff_eq] at h
      rw [val,mul_add,cast_vanish hz h.1,zero_add,← mul_assoc]
      exact ih (by rw [← mul_assoc,hz,zero_mul]) (by rw [mul_comm z u,← mul_assoc,← pow_succ];exact hu) h.2

def clean : Z → Bool
  | [] => true
  | x::xs => x%49 == 0 && cut 7 xs

lemma clean_zero {xs : Z} (h : clean xs = true) : val p.u xs = 0 := by
  cases xs with
  | nil => rfl
  | cons x xs =>
    simp only [clean,Bool.and_eq_true,beq_iff_eq] at h
    obtain ⟨k,hk⟩ := Int.dvd_of_emod_eq_zero h.1
    have ht : (49:R) = 0 := by linear_combination p.seven
    rw [val,hk,Int.cast_mul,Int.cast_ofNat,ht,zero_mul,zero_add]
    exact cut_zero p.su (by rw [← pow_succ];exact p.u8) h.2

def J.zero (x : J) := clean x.a && cut 4 x.b && x.c%7 == 0 && x.e%7 == 0 && x.f%7 == 0

lemma J.sound {x : J} (h : x.zero=true) : x.eval p = 0 := by
  simp only [J.zero,Bool.and_eq_true,beq_iff_eq] at h
  obtain ⟨⟨⟨⟨ha,hb⟩,hc⟩,he⟩,hf⟩ := h
  have hw : 7*p.w^2=0 := by rw [sq,← mul_assoc,p.sw,zero_mul]
  rw [eval,clean_zero p ha,cut_zero p.sw p.uw hb,cast_vanish hw hc,cast_vanish p.sv he,cast_vanish p.sg hf]
  simp

end MF01.Extra7
