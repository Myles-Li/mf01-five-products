import NLA.MF01.DigitSum13

/-! A five-variable certificate checker. The digit test itself is the one
from v1.1. All size checks and all polynomial identities live in the kernel. -/
namespace MF01.Fibre
open Digits13
set_option maxHeartbeats 1200000
set_option linter.unusedSectionVars false
theorem low {u x : ℕ} (h : u &&& x = u) : u % 2 ≤ x % 2 := by
  by_cases he : u % 2 = 1
  · have := Nat.and_mod_two_eq_one.mp (show (u &&& x) % 2 = 1 by rw [h, he])
    omega
  omega

theorem joinBit {u x : ℕ} (h : u/2 &&& (x/2) = u/2) (he : u%2 ≤ x%2) :
    u &&& x = u := by
  have hd : (u &&& x)/2=u/2 := Nat.and_div_two.trans h
  have hm : (u &&& x)%2=1 ↔ u%2=1 := by rw [Nat.and_mod_two_eq_one]; omega
  omega

/-- Assign any selected output bits of an addition back to the two inputs,
including the case where both low bits contribute to the same carry. -/
theorem cut (a b q : ℕ) (h : q &&& (a+b) = q) :
    ∃ x y, x &&& a = x ∧ y &&& b = y ∧ q=x+y := by
  by_cases ha : a=0
  · subst a; exact ⟨0,q,by simp,by simpa using h,by simp⟩
  by_cases hb : b=0
  · subst b; exact ⟨q,0,by simpa using h,by simp,by simp⟩
  have he := low h
  have hd := congrArg (fun n => n/2) h
  simp only [Nat.and_div_two] at hd
  by_cases hc : a%2=1 ∧ b%2=1
  · rw [show (a+b)/2 = a/2+(b/2+1) by omega] at hd
    obtain ⟨x,v,hx,hv,eq⟩ := cut (a/2) (b/2+1) (q/2) hd
    obtain ⟨y,z,hy,hz,eq'⟩ := cut (b/2) 1 v hv
    have hz' := Nat.and_le_right (n:=z) (m:=1)
    rw [hz] at hz'
    refine ⟨2*x+z,2*y+z,joinBit ?_ (by omega),joinBit ?_ (by omega),by omega⟩
    · rwa [show (2*x+z)/2=x by omega]
    · rwa [show (2*y+z)/2=y by omega]
  · rw [show (a+b)/2=a/2+b/2 by omega] at hd
    obtain ⟨x,y,hx,hy,eq⟩ := cut (a/2) (b/2) (q/2) hd
    refine ⟨2*x+min (q%2) (a%2),2*y+(q%2-a%2),joinBit ?_ (by omega),
      joinBit ?_ (by omega),by omega⟩
    · rwa [show (2*x+min (q%2) (a%2))/2=x by omega]
    · rwa [show (2*y+(q%2-a%2))/2=y by omega]
termination_by a+b
decreasing_by all_goals omega

structure D where
  z : ℕ
  c : ℕ
  d : ℕ
  e : ℕ
  g : ℕ

def key (w : D) := w.z+76*(w.c+15*(w.d+19*(w.e+10*w.g)))
def B : ℕ := 2^56
def zero : D := ⟨0,0,0,0,0⟩
def inc (u v : D) : D := ⟨u.z+v.z,u.c+v.c,u.d+v.d,u.e+v.e,u.g+v.g⟩
def mx (u v : D) : D := ⟨max u.z v.z,max u.c v.c,max u.d v.d,max u.e v.e,max u.g v.g⟩
def fits (u : D) := u.z<76 ∧ u.c<15 ∧ u.d<19 ∧ u.e<10
instance (u : D) : Decidable (fits u) := by unfold fits; infer_instance

structure Cell where
  w : D
  mass : ℕ
  code : ℕ

def atom (n : ℕ) (w : D) : Cell := ⟨w,n,n*B^key w⟩
def add (a b : Cell) : Cell := ⟨mx a.w b.w,a.mass+b.mass,a.code+b.code⟩
def mul (a b : Cell) : Cell := ⟨inc a.w b.w,a.mass*b.mass,a.code*b.code⟩
variable {F : Type*} [Field F]
structure Pt (F : Type*) where
  z : F
  c : F
  d : F
  e : F
  g : F

def ev (p : Pt F) (w : D) := p.z^w.z*p.c^w.c*p.d^w.d*p.e^w.e*p.g^w.g

inductive Good (p : Pt F) : Cell → F → Prop
  | mon (n : ℕ) (w : D) : Good p (atom n w) ((n:F)*ev p w)
  | plus {a b : Cell} {u v : F} : Good p a u → Good p b v → Good p (add a b) (u+v)

variable {p : Pt F} {r s : Cell} {u v : F}

lemma Good.times (h : Good p r u) (k : Good p s v) : Good p (mul r s) (u*v) := by
  induction h with
  | mon a i =>
    induction k with
    | mon b j =>
      have he : key (inc i j) = key i + key j := by unfold key inc; simp only; omega
      have hm : mul (atom a i) (atom b j)=atom (a*b) (inc i j) := by
        simp only [mul,atom,he,pow_add,mul_mul_mul_comm a]
      rw [hm]
      convert Good.mon (p:=p) (a*b) (inc i j) using 1
      simp only [Nat.cast_mul,ev,inc,pow_add]
      ring
    | @plus l m _ _ _ _ ih ik =>
      rw [show mul (atom a i) (add l m)=add (mul (atom a i) l) (mul (atom a i) m)
        by simp only [mul,add,inc,mx,max_add_add_left,mul_add],mul_add]
      exact ih.plus ik
  | @plus l m _ _ _ _ ih ik =>
    rw [show mul (add l m) s=add (mul l s) (mul m s)
      by simp only [mul,add,inc,mx,max_add_add_right,add_mul],add_mul]
    exact ih.plus ik

def decode (p : Pt F) (l : ℕ) := ev p
  ⟨l%76,l/76%15,l/76/15%19,l/76/15/19%10,l/76/15/19/10⟩

lemma decoded {w : D} (h : fits w) : decode p (key w)=ev p w := by
  unfold decode
  congr 1
  rcases w with ⟨a,b,c,d,e⟩
  simp only [D.mk.injEq,key,fits] at *
  omega

lemma Good.encode (h : Good p r u) (hi : fits r.w) :
    ∃ f : (ℕ → F) → F, Sum B r.mass r.code f ∧ f (decode p)=u := by
  induction h with
  | mon a i => exact ⟨_,Sum.term a (key i),congrArg ((a:F)*·) (decoded hi)⟩
  | plus _ _ ih ik =>
    simp only [fits,add,mx,max_lt_iff] at hi
    obtain ⟨f,hf,ef⟩ := ih (by unfold fits; tauto)
    obtain ⟨g,hg,eg⟩ := ik (by unfold fits; tauto)
    exact ⟨_,hf.add hg,by simp only [ef,eg]⟩

/-- A submask is itself the packing of a polynomial bounded by the same box. -/
lemma Good.select (h : Good p r u) (q : ℕ) (hq : q &&& r.code=q) :
    ∃ m v, m ≤ r.mass ∧ Good p ⟨r.w,m,q⟩ v := by
  induction h generalizing q with
  | mon n w =>
    change q &&& (n*B^key w) = q at hq
    have hz := congrArg (fun t => t % 2^(56*key w)) hq
    rw [Nat.and_mod_two_pow, pow_mul] at hz
    change (q%B^key w &&& (n*B^key w % B^key w)) = q%B^key w at hz
    rw [Nat.mul_mod_left,Nat.and_zero] at hz
    obtain ⟨m,hm⟩ := Nat.dvd_of_mod_eq_zero hz.symm
    rw [mul_comm] at hm
    subst q
    have hb : m≤n := by
      have ht := Nat.and_le_right (n:=m*B^key w) (m:=n*B^key w)
      rw [hq] at ht
      exact le_of_mul_le_mul_right ht (by unfold B; positivity)
    exact ⟨m,_,hb,Good.mon m w⟩
  | @plus l k _ _ _ _ ih ik =>
    obtain ⟨x,y,hx,hy,he⟩ := cut l.code k.code q hq
    obtain ⟨a,u,ha,hu⟩ := ih x hx
    obtain ⟨b,v,hb,hv⟩ := ik y hy
    subst q
    exact ⟨_,_,Nat.add_le_add ha hb,hu.plus hv⟩

def check (n : ℕ) (r : Cell) : Bool :=
  decide (fits r.w) && decide (r.mass < B) && passes 56 n r.code

theorem Good.vanish [CharP F 13] (h : Good p r u) {n} (ht : check n r=true) : u=0 := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq] at ht
  obtain ⟨f,hf,he⟩ := h.encode ht.1.1
  exact he.symm.trans (hf.sound (k:=56) (by decide) ht.1.2 ht.2 _)
end MF01.Fibre
