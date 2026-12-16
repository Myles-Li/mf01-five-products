import NLA.MF01.DigitExpr13
import NLA.MF01.TenChart17

/-! Exact no-carry test for the (10,17) slice certificates. Reuse the
existing sum and homogeneous expression semantics. Five bits are
reserved per digit because the modulus is now 17. -/
namespace MF01.LastGate.Ten17.Code
open Digits13 Digits13.Weighted
variable {F : Type*} [Field F] [CharP F 17] {m n : ℕ} {u : (ℕ → F) → F}

def mask (k n : ℕ) := ((2^k)^n-1)/(2^k-1)*(2^k/32-1)

def passes (k n y : ℕ) : Bool :=
  let q := y/17
  decide (y=17*q) && decide (q &&& mask k n=q)

lemma mask_step {k : ℕ} (hk : 1<2^k) (n : ℕ) :
    mask k (n+1)=(2^k/32-1)+2^k*mask k n := by
  have he : ((2^k)^(n+1)-1)=(1+2^k*(((2^k)^n-1)/(2^k-1)))*(2^k-1) := by
    rw [add_mul,one_mul,mul_assoc,geom_nat hk,Nat.mul_sub_one,pow_succ']
    have hle : 2^k≤2^k*(2^k)^n := Nat.le_mul_of_pos_right _ (by positivity)
    omega
  rw [mask,mask,he,Nat.mul_div_cancel _ (by omega),add_mul,one_mul,mul_assoc]

lemma bound_digit {k n q : ℕ} (hk : 1<2^k)
    (h : q &&& mask k (n+1)=q) :
    17*(q%2^k)<2^k ∧ (q/2^k &&& mask k n=q/2^k) := by
  have h0 : 2^k/32-1<2^k := by omega
  have hm := congrArg (fun t => t%2^k) h
  have hd := congrArg (fun t => t/2^k) h
  rw [mask_step hk,Nat.and_mod_two_pow,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt h0] at hm
  rw [mask_step hk,and_div,Nat.add_mul_div_left _ _ (by omega),Nat.div_eq_of_lt h0,zero_add] at hd
  have hl := Nat.and_le_right (n:=q%2^k) (m:=2^k/32-1)
  rw [hm] at hl
  exact ⟨by omega,hd⟩

lemma peel {k n q u v : ℕ} (hk : 1<2^k) (hu : u<2^k)
    (h : q &&& mask k (n+1)=q) (he : u+2^k*v=17*q) :
    17 ∣ u ∧ v=17*(q/2^k) ∧ q/2^k &&& mask k n=q/2^k := by
  obtain ⟨hl,hh⟩ := bound_digit hk h
  have hq : 17*q=17*(q%2^k)+2^k*(17*(q/2^k)) := by
    conv_lhs => rw [← Nat.mod_add_div q (2^k)]
    ring
  rw [hq] at he
  have hm := congrArg (fun t => t%2^k) he
  rw [Nat.add_mul_mod_self_left,Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt hu,Nat.mod_eq_of_lt hl] at hm
  rw [hm] at he
  exact ⟨⟨_,hm⟩,Nat.eq_of_mul_eq_mul_left (by omega) (Nat.add_left_cancel he),hh⟩


lemma vanishing {k j q : ℕ} (hk : 1<2^k) (h : Digits13.Sum (2^k) m n u)
    (hm : m<2^k) (hn : n=17*q) (ht : q &&& mask k j=q) (f : ℕ → F) : u f=0 := by
  induction j generalizing u m n q f with
  | zero =>
    have hz : q=0 := by
      simpa only [mask,pow_zero,tsub_self,Nat.zero_div,zero_mul,Nat.and_zero] using ht.symm
    exact h.empty (by omega) (by rw [hn,hz,mul_zero]) f
  | succ j ih =>
    obtain ⟨a,r,s,v,ha,hr,he,hv,hf⟩ := h.split
    obtain ⟨h0,h1,h2⟩ := peel hk (ha.trans_lt hm) ht (he.symm.trans hn)
    rw [hf,ih hv (hr.trans_lt hm) h1 h2,(CharP.cast_eq_zero_iff F 17 a).mpr h0,
      zero_mul,add_zero]



def test (k n w : ℕ) (r : Weighted.Cell) :=
  r.valid && decide (r.wt=w) && decide (1<2^k) &&
    decide (r.mass<2^k) && passes k n r.code

theorem sound {k j w : ℕ} {G : Grading F} {r : Weighted.Cell} {v : F}
    (h : Weighted.Good G (2^k) r v) (ht : test k j w r=true)
    (f : ℕ → F) (hf : ∀ i y, G.mon w i y → f i=y) : v=0 := by
  simp only [test,Bool.and_eq_true,decide_eq_true_eq] at ht
  obtain ⟨⟨⟨⟨hv,hw⟩,hk⟩,hm⟩,hc⟩ := ht
  subst w
  obtain ⟨g,hg,eg⟩ := (h hv).encode f hf
  simp only [passes,Bool.and_eq_true,decide_eq_true_eq] at hc
  exact eg.symm.trans (vanishing hk hg hm hc.1 hc.2 _)
end MF01.LastGate.Ten17.Code
