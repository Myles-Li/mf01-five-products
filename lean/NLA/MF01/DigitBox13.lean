import NLA.MF01.DigitSum13

/-! Mixed radix for three variables. Width checks apply to the first
two exponents. The last exponent does not need a separate bound. -/
namespace MF01.Digits13

structure Box where
  bits : ℕ
  s : ℕ
  t : ℕ

structure Cell where
  i : ℕ
  j : ℕ
  mass : ℕ
  code : ℕ

def key (p : Box) (i j k : ℕ) := i+p.s*(j+p.t*k)
def atom (p : Box) (a i j k : ℕ) : Cell :=
  ⟨i,j,a,a*(2^p.bits)^key p i j k⟩
def plus (x y : Cell) : Cell :=
  ⟨max x.i y.i,max x.j y.j,x.mass+y.mass,x.code+y.code⟩
def times (x y : Cell) : Cell :=
  ⟨x.i+y.i,x.j+y.j,x.mass*y.mass,x.code*y.code⟩

def verify (p : Box) (n : ℕ) (r : Cell) : Bool :=
  decide (1<2^p.bits) && decide (r.i<p.s) && decide (r.j<p.t) &&
    decide (r.mass<2^p.bits) && passes p.bits n r.code

variable {F : Type*} [Field F] {p : Box} {x y z u v : F} {r s : Cell}

inductive Good (p : Box) (x y z : F) : Cell → F → Prop
  | term (a i j k : ℕ) : Good p x y z (atom p a i j k) ((a:F)*(x^i*y^j*z^k))
  | add {r s : Cell} {u v : F} : Good p x y z r u → Good p x y z s v →
      Good p x y z (plus r s) (u+v)

lemma dist_right (a b c : Cell) :
    times (plus a b) c=plus (times a c) (times b c) := by
  simp only [times,plus,add_mul,max_add_add_right]

lemma dist_left (a b c : Cell) :
    times a (plus b c)=plus (times a b) (times a c) := by
  simp only [times,plus,mul_add,max_add_add_left]

lemma term_term (p : Box) (a i j k b l m n : ℕ) :
    times (atom p a i j k) (atom p b l m n)=atom p (a*b) (i+l) (j+m) (k+n) := by
  have he : key p (i+l) (j+m) (k+n)=key p i j k+key p l m n := by unfold key;ring
  simp only [times,atom,he,pow_add,mul_mul_mul_comm a]

lemma Good.mul (h : Good p x y z r u) (g : Good p x y z s v) :
    Good p x y z (times r s) (u*v) := by
  induction h with
  | term a i j k =>
    induction g with
    | term b l m n =>
      rw [term_term]
      convert Good.term (p:=p) (x:=x) (y:=y) (z:=z) (a*b) (i+l) (j+m) (k+n) using 1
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

lemma Good.encode (h : Good p x y z r u) (hi : r.i<p.s) (hj : r.j<p.t) :
    ∃ f : (ℕ → F) → F, Sum (2^p.bits) r.mass r.code f ∧ f (decode p x y z)=u := by
  induction h with
  | term a i j k =>
    refine ⟨_,Sum.term a (key p i j k),?_⟩
    exact congrArg ((a:F)*·) (decode_key hi hj k)
  | add _ _ ih ik =>
    simp only [plus,max_lt_iff] at hi hj
    obtain ⟨f,hf,ef⟩ := ih hi.1 hj.1
    obtain ⟨g,hg,eg⟩ := ik hi.2 hj.2
    exact ⟨_,hf.add hg,by simp only [ef,eg]⟩

theorem Good.vanish [CharP F 13] {n : ℕ} (h : Good p x y z r u) (ht : verify p n r=true) :
    u=0 := by
  simp only [verify,Bool.and_eq_true,decide_eq_true_eq] at ht
  obtain ⟨⟨⟨⟨hk,hi⟩,hj⟩,hm⟩,hc⟩ := ht
  obtain ⟨f,hf,he⟩ := h.encode hi hj
  exact he.symm.trans (hf.sound hk hm hc _)

end MF01.Digits13
