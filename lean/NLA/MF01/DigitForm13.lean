import NLA.MF01.DigitBox13

/-! Integer certificates of polynomial identities in characteristic 13.
All circuits use nonnegative integer coefficients. In particular, unary
minus is multiplication by 12 before the packed calculation. -/
namespace MF01.Digits13

inductive Form
  | mono (a i j k : ℕ)
  | plus (f g : Form)
  | times (f g : Form)

namespace Form
instance (n : ℕ) : OfNat Form n := ⟨mono n 0 0 0⟩
instance : Add Form := ⟨plus⟩
instance : Mul Form := ⟨times⟩
instance : Neg Form := ⟨fun f => 12*f⟩
instance : Sub Form := ⟨fun f g => f + -g⟩

def power (f : Form) : ℕ → Form
  | 0 => 1
  | n+1 => f*power f n
instance : Pow Form ℕ := ⟨power⟩

def X₁ : Form := mono 1 1 0 0
def X₂ : Form := mono 1 0 1 0
def X₃ : Form := mono 1 0 0 1

def run (p : Box) : Form → Cell
  | mono a i j k => atom p a i j k
  | plus u v => Digits13.plus (run p u) (run p v)
  | times u v => Digits13.times (run p u) (run p v)

def test (p : Box) (n : ℕ) (f : Form) := verify p n (run p f)

variable {F : Type*} [Field F] (x y z : F)

def ev : Form → F
  | mono a i j k => a*(x^i*y^j*z^k)
  | plus f g => ev f+ev g
  | times f g => ev f*ev g

lemma good (p : Box) (f : Form) : Good p x y z (run p f) (ev x y z f) := by
  induction f with
  | mono a i j k => exact Good.term a i j k
  | plus f g ih ig => exact ih.add ig
  | times f g ih ig => exact ih.mul ig

lemma ev_nat (n : ℕ) : ev x y z (OfNat.ofNat n)= (n:F) := by
  change ev x y z (mono n 0 0 0)=_
  simp [ev]

@[simp] lemma ev_zero : ev x y z 0=0 := by simpa using ev_nat x y z 0
@[simp] lemma ev_one : ev x y z 1=1 := by simpa using ev_nat x y z 1
@[simp] lemma ev_num (n : ℕ) [n.AtLeastTwo] :
    ev x y z (OfNat.ofNat n)=OfNat.ofNat n := (ev_nat x y z n).trans (Nat.cast_ofNat (n:=n))

@[simp] lemma ev_X₁ : ev x y z X₁=x := by simp [X₁,ev]
@[simp] lemma ev_X₂ : ev x y z X₂=y := by simp [X₂,ev]
@[simp] lemma ev_X₃ : ev x y z X₃=z := by simp [X₃,ev]
@[simp] lemma ev_add (f g : Form) : ev x y z (f+g)=ev x y z f+ev x y z g := by rfl
@[simp] lemma ev_mul (f g : Form) : ev x y z (f*g)=ev x y z f*ev x y z g := by rfl

@[simp] lemma ev_pow (f : Form) (n : ℕ) : ev x y z (f^n)=ev x y z f^n := by
  change ev x y z (power f n)=_
  induction n with
  | zero => simp [power]
  | succ n ih => rw [power,ev_mul,ih,pow_succ']

variable [CharP F 13]
@[simp] lemma ev_neg (f : Form) : ev x y z (-f)= -ev x y z f := by
  change ev x y z (12*f)=_
  rw [ev_mul,ev_num]
  linear_combination ev x y z f * (LastGate.zero13 (F:=F))

@[simp] lemma ev_sub (f g : Form) : ev x y z (f-g)=ev x y z f-ev x y z g := by
  rw [show f-g=f+ -g from rfl,ev_add,ev_neg,sub_eq_add_neg]

theorem checked {p : Box} {n : ℕ} {f : Form} (ht : test p n f=true) :
    ev x y z f=0 := (good x y z p f).vanish ht

theorem same {p : Box} {n : ℕ} {f g : Form} (ht : test p n (f-g)=true) :
    ev x y z f=ev x y z g := by
  have he := checked x y z ht
  rwa [ev_sub,sub_eq_zero] at he

end Form
end MF01.Digits13
