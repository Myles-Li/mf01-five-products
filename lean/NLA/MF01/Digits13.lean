import NLA.MF01.LastBinomial

/-! A no-carry check in characteristic 13. A single mask on the
integer quotient certifies that multiplication by 13 cannot carry.
There is no bound on the number of digits outside the checked range:
the mask itself forces those digits to vanish. -/
namespace MF01.Digits13

def mask (k n : ℕ) := ((2^k)^n-1)/(2^k-1)*(2^k/16-1)

def passes (k n y : ℕ) : Bool :=
  let q := y/13
  decide (y=13*q) && decide (q &&& mask k n=q)

lemma and_div (x y k : ℕ) :
    (x &&& y)/2^k = x/2^k &&& (y/2^k) := by
  simp only [← Nat.shiftRight_eq_div_pow]
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_shiftRight,Nat.testBit_and]

lemma geom_nat {B : ℕ} (hb : 1<B) (n : ℕ) :
    ((B^n-1)/(B-1))*(B-1)=B^n-1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h : B^(n+1)-1=(1+B*((B^n-1)/(B-1)))*(B-1) := by
      rw [add_mul,one_mul,mul_assoc,ih,Nat.mul_sub_one,pow_succ']
      have hle : B≤B*B^n := Nat.le_mul_of_pos_right _ (by positivity)
      omega
    rw [h,Nat.mul_div_cancel _ (by omega)]

lemma mask_step {k : ℕ} (hk : 1<2^k) (n : ℕ) :
    mask k (n+1)=(2^k/16-1)+2^k*mask k n := by
  have he : ((2^k)^(n+1)-1)=(1+2^k*(((2^k)^n-1)/(2^k-1)))*(2^k-1) := by
    rw [add_mul,one_mul,mul_assoc,geom_nat hk,Nat.mul_sub_one,pow_succ']
    have hle : 2^k≤2^k*(2^k)^n := Nat.le_mul_of_pos_right _ (by positivity)
    omega
  rw [mask,mask,he,Nat.mul_div_cancel _ (by omega),add_mul,one_mul,mul_assoc]

lemma bound_digit {k n q : ℕ} (hk : 1<2^k)
    (h : q &&& mask k (n+1)=q) :
    13*(q%2^k)<2^k ∧ (q/2^k &&& mask k n=q/2^k) := by
  have h0 : 2^k/16-1<2^k := by omega
  have hm := congrArg (fun t => t%2^k) h
  have hd := congrArg (fun t => t/2^k) h
  rw [mask_step hk,Nat.and_mod_two_pow,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt h0] at hm
  rw [mask_step hk,and_div,Nat.add_mul_div_left _ _ (by omega),Nat.div_eq_of_lt h0,zero_add] at hd
  have hl := Nat.and_le_right (n:=q%2^k) (m:=2^k/16-1)
  rw [hm] at hl
  exact ⟨by omega,hd⟩

lemma peel {k n q u v : ℕ} (hk : 1<2^k) (hu : u<2^k)
    (h : q &&& mask k (n+1)=q) (he : u+2^k*v=13*q) :
    13 ∣ u ∧ v=13*(q/2^k) ∧ q/2^k &&& mask k n=q/2^k := by
  obtain ⟨hl,hh⟩ := bound_digit hk h
  have hq : 13*q=13*(q%2^k)+2^k*(13*(q/2^k)) := by
    conv_lhs => rw [← Nat.mod_add_div q (2^k)]
    ring
  rw [hq] at he
  have hm := congrArg (fun t => t%2^k) he
  rw [Nat.add_mul_mod_self_left,Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt hu,Nat.mod_eq_of_lt hl] at hm
  rw [hm] at he
  exact ⟨⟨_,hm⟩,Nat.eq_of_mul_eq_mul_left (by omega) (Nat.add_left_cancel he),hh⟩

end MF01.Digits13
