import NLA.MF01.DigitForm13

/-! A ring version of the digit certificates. For a nilpotent
third variable the verifier only needs the first three blocks.
The sum bound continues to apply to the entire expression. -/
namespace MF01.Digits13.Taylor
section
variable {F : Type*} [CommRing F] [CharP F 13] {B : ℕ}

inductive Packed (B : ℕ) : ℕ → ℕ → ((ℕ → F) → F) → Prop
  | term (a i : ℕ) : Packed B a (a*B^i) (fun f => (a:F)*f i)
  | add {a b m n : ℕ} {u v : (ℕ → F) → F} :
      Packed B a m u → Packed B b n v → Packed B (a+b) (m+n) (fun f => u f+v f)

namespace Packed
variable {m n : ℕ} {u : (ℕ → F) → F}

omit [CharP F 13] in
lemma split (h : Packed B m n u) :
    ∃ a r s v, a≤m ∧ r≤m ∧ n=a+B*s ∧ Packed B r s v ∧
      ∀ f : ℕ → F, u f=(a:F)*f 0+v (fun i => f (i+1)) := by
  induction h with
  | term a i =>
    cases i with
    | zero =>
      exact ⟨a,0,0*B^0,_,le_rfl,Nat.zero_le _,by simp,Packed.term 0 0,by simp⟩
    | succ i =>
      exact ⟨0,a,a*B^i,_,Nat.zero_le _,le_rfl,by rw [pow_succ];ring,Packed.term a i,by simp⟩
  | add _ _ ih ik =>
    obtain ⟨a,r,s,v,ha,hr,he,hv,hf⟩ := ih
    obtain ⟨b,t,z,w,hb,ht,hg,hw,hh⟩ := ik
    refine ⟨a+b,r+t,s+z,_,Nat.add_le_add ha hb,Nat.add_le_add hr ht,?_,hv.add hw,?_⟩
    · rw [he,hg];ring
    intro f
    simp only [hf,hh,Nat.cast_add]
    ring

omit [CharP F 13] in
lemma zero_values (h : Packed B m n u) (f : ℕ → F) (hf : ∀ i, f i=0) : u f=0 := by
  induction h with
  | term a i => simp [hf]
  | add _ _ ih ik => simp only [ih,ik,zero_add]

lemma step_mod {a r j : ℕ} (ha : a<B) :
    (a+B*r)%B^(j+1)=a+B*(r%B^j) := by
  have hB : 0<B := by omega
  have hlt : a+B*(r%B^j)<B^(j+1) := by
    have hh := Nat.mul_le_mul_left B (Nat.mod_lt r (pow_pos hB j))
    rw [pow_succ']
    rw [Nat.succ_eq_add_one,mul_add,mul_one] at hh
    omega
  have he : a+B*r=a+B*(r%B^j)+B^(j+1)*(r/B^j) := by
    rw [pow_succ',mul_assoc,add_assoc,← mul_add,Nat.mod_add_div]
  rw [he,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hlt]

lemma vanish {k j q : ℕ} (hk : 1<2^k) (h : Packed (2^k) m n u)
    (hm : m<2^k) (hn : n%(2^k)^j=13*q) (ht : q &&& mask k j=q)
    (f : ℕ → F) (hf : ∀ l, j≤l → f l=0) : u f=0 := by
  induction j generalizing u m n q f with
  | zero => exact h.zero_values f (fun i => hf i (Nat.zero_le _))
  | succ j ih =>
    obtain ⟨a,r,s,v,ha,hr,he,hv,hu⟩ := h.split
    rw [he,step_mod (ha.trans_lt hm)] at hn
    obtain ⟨h0,h1,h2⟩ := peel hk (ha.trans_lt hm) ht hn
    rw [hu,ih hv (hr.trans_lt hm) h1 h2 _ (fun l hl => hf (l+1) (by omega)),
      (CharP.cast_eq_zero_iff F 13 a).mpr h0,zero_mul,zero_add]

end Packed
end
section

variable {F : Type*} [CommRing F] {p : Box} {x y z u v : F} {r s : Cell}

inductive Valid (p : Box) (x y z : F) : Cell → F → Prop
  | term (a i j k : ℕ) : Valid p x y z (atom p a i j k) ((a:F)*(x^i*y^j*z^k))
  | add {r s : Cell} {u v : F} : Valid p x y z r u → Valid p x y z s v →
      Valid p x y z (plus r s) (u+v)

lemma Valid.mul (h : Valid p x y z r u) (g : Valid p x y z s v) :
    Valid p x y z (times r s) (u*v) := by
  induction h with
  | term a i j k =>
    induction g with
    | term b l m n =>
      rw [term_term]
      convert Valid.term (p:=p) (x:=x) (y:=y) (z:=z) (a*b) (i+l) (j+m) (k+n) using 1
      rw [Nat.cast_mul,pow_add,pow_add,pow_add]
      ring
    | add _ _ ih ik =>
      rw [dist_left,mul_add]
      exact ih.add ik
  | add _ _ ih ik =>
    rw [dist_right,add_mul]
    exact ih.add ik

def decode (p : Box) (x y z : F) (l : ℕ) :=
  x^(l%p.s)*y^(l/p.s%p.t)*z^(l/p.s/p.t)

lemma decode_key {i j : ℕ} (hi : i<p.s) (hj : j<p.t) (k : ℕ) :
    decode p x y z (key p i j k)=x^i*y^j*z^k := by
  unfold decode key
  rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hi,
    Nat.add_mul_div_left _ _ (by omega),Nat.div_eq_of_lt hi,zero_add,
    Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hj,Nat.add_mul_div_left _ _ (by omega),
    Nat.div_eq_of_lt hj,zero_add]

lemma Valid.encode (h : Valid p x y z r u) (hi : r.i<p.s) (hj : r.j<p.t) :
    ∃ f : (ℕ → F) → F, Packed (2^p.bits) r.mass r.code f ∧ f (decode p x y z)=u := by
  induction h with
  | term a i j k =>
    refine ⟨_,Packed.term a (key p i j k),?_⟩
    exact congrArg ((a:F)*·) (decode_key hi hj k)
  | add _ _ ih ik =>
    simp only [plus,max_lt_iff] at hi hj
    obtain ⟨f,hf,ef⟩ := ih hi.1 hj.1
    obtain ⟨g,hg,eg⟩ := ik hi.2 hj.2
    exact ⟨_,hf.add hg,by simp only [ef,eg]⟩

def verifyLow (p : Box) (r : Cell) : Bool :=
  decide (1<2^p.bits) && decide (r.i<p.s) && decide (r.j<p.t) &&
    decide (r.mass<2^p.bits) &&
    passes p.bits (p.s*p.t*3) (r.code%(2^p.bits)^(p.s*p.t*3))

theorem Valid.vanish [CharP F 13] (h : Valid p x y z r u)
    (hz : z^3=0) (ht : verifyLow p r=true) : u=0 := by
  simp only [verifyLow,passes,Bool.and_eq_true,decide_eq_true_eq] at ht
  obtain ⟨⟨⟨⟨hk,hi⟩,hj⟩,hm⟩,hc,hd⟩ := ht
  obtain ⟨f,hf,he⟩ := h.encode hi hj
  rw [← he]
  apply Packed.vanish hk hf hm hc hd
  intro l hl
  have hh : 3≤l/p.s/p.t := by
    rw [Nat.div_div_eq_div_mul,Nat.le_div_iff_mul_le (Nat.mul_pos (by omega) (by omega)),mul_comm]
    exact hl
  rw [decode,show l/p.s/p.t=3+(l/p.s/p.t-3) by omega,pow_add,hz,zero_mul,mul_zero]

end
open Form
variable {F : Type*} [CommRing F] (x y z : F)

def at3 : Form → F
  | mono a i j k => a*(x^i*y^j*z^k)
  | Form.plus f g => at3 f+at3 g
  | Form.times f g => at3 f*at3 g

lemma good (p : Box) (f : Form) : Valid p x y z (run p f) (at3 x y z f) := by
  induction f with
  | mono a i j k => exact Valid.term a i j k
  | plus f g ih ig => exact ih.add ig
  | times f g ih ig => exact ih.mul ig

lemma at3_nat (n : ℕ) : at3 x y z (OfNat.ofNat n)= (n:F) := by
  change at3 x y z (mono n 0 0 0)=_
  simp [at3]

@[simp] lemma at3_zero : at3 x y z 0=0 := by simpa using at3_nat x y z 0
@[simp] lemma at3_one : at3 x y z 1=1 := by simpa using at3_nat x y z 1
@[simp] lemma at3_num (n : ℕ) [n.AtLeastTwo] :
    at3 x y z (OfNat.ofNat n)=OfNat.ofNat n := (at3_nat x y z n).trans (Nat.cast_ofNat (n:=n))

@[simp] lemma at3_X₁ : at3 x y z X₁=x := by simp [X₁,at3]
@[simp] lemma at3_X₂ : at3 x y z X₂=y := by simp [X₂,at3]
@[simp] lemma at3_X₃ : at3 x y z X₃=z := by simp [X₃,at3]
@[simp] lemma at3_add (f g : Form) : at3 x y z (f+g)=at3 x y z f+at3 x y z g := by rfl
@[simp] lemma at3_mul (f g : Form) : at3 x y z (f*g)=at3 x y z f*at3 x y z g := by rfl

@[simp] lemma at3_pow (f : Form) (n : ℕ) : at3 x y z (f^n)=at3 x y z f^n := by
  change at3 x y z (power f n)=_
  induction n with
  | zero => simp [power]
  | succ n ih => rw [power,at3_mul,ih,pow_succ']

variable [CharP F 13]
@[simp] lemma at3_neg (f : Form) : at3 x y z (-f)= -at3 x y z f := by
  change at3 x y z (12*f)=_
  rw [at3_mul,at3_num]
  have h : (13:F)=0 := by exact_mod_cast (CharP.cast_eq_zero_iff F 13 13).mpr dvd_rfl
  linear_combination at3 x y z f * h

@[simp] lemma at3_sub (f g : Form) : at3 x y z (f-g)=at3 x y z f-at3 x y z g := by
  rw [show f-g=f+ -g from rfl,at3_add,at3_neg,sub_eq_add_neg]

def Check (f g : Form) : Prop := ∃ p, verifyLow p (run p (f-g))=true

theorem Check.eq {f g : Form} (h : Check f g) (hz : z^3=0) :
    at3 x y z f=at3 x y z g := by
  obtain ⟨p,hp⟩ := h
  have he := (good x y z p (f-g)).vanish hz hp
  rwa [at3_sub,sub_eq_zero] at he

end MF01.Digits13.Taylor
