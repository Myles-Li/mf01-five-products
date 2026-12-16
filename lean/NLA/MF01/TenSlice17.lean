import NLA.MF01.TenDigits17

/-! The weight-one coefficient of the reversed quintic vanishes on
this slice. Its other coefficients have weights 2,3,4,5. The endpoint
value contributes the remaining variable of weight 15. -/
open Polynomial
namespace MF01.LastGate.Ten17.Slice
open Digits13.Weighted
variable {F : Type*} [Field F]

inductive Slot
  | y | r | s | e | h
abbrev Term := Expr Slot

def stamp : Slot → ℕ × ℕ
  | .y => (2,0)
  | .r => (3,1)
  | .s => (4,29)
  | .e => (5,638)
  | .h => (15,11484)

def point (y r s e h : F) : Slot → F
  | .y => y
  | .r => r
  | .s => s
  | .e => e
  | .h => h

def grading (p : Slot → F) : Grading F where
  mon w i v := ∃ a b c d e : ℕ,
    w=2*a+3*b+4*c+5*d+15*e ∧ i=b+29*(c+22*(d+18*e)) ∧
      v=p .y^a*p .r^b*p .s^c*p .e^d*p .h^e
  one := ⟨0,0,0,0,0,rfl,rfl,by simp⟩
  times := by
    rintro _ _ _ _ _ _ ⟨a,b,c,d,e,rfl,rfl,rfl⟩ ⟨f,g,h,j,k,rfl,rfl,rfl⟩
    exact ⟨a+f,b+g,c+h,d+j,e+k,by ring,by ring,by simp only [pow_add];ring⟩

lemma generates (p : Slot → F) (i : Slot) :
    (grading p).mon (stamp i).1 (stamp i).2 (p i) := by
  cases i
  · exact ⟨1,0,0,0,0,rfl,rfl,by simp⟩
  · exact ⟨0,1,0,0,0,rfl,rfl,by simp⟩
  · exact ⟨0,0,1,0,0,rfl,rfl,by simp⟩
  · exact ⟨0,0,0,1,0,rfl,rfl,by simp⟩
  · exact ⟨0,0,0,0,1,rfl,rfl,by simp⟩

def decode (p : Slot → F) (w i : ℕ) :=
  let b := i%29
  let c := i/29%22
  let d := i/29/22%18
  let e := i/29/22/18
  p .y^((w-(3*b+4*c+5*d+15*e))/2)*p .r^b*p .s^c*p .e^d*p .h^e

lemma decode_ok (p : Slot → F) (w : ℕ) (hw : w≤85) :
    ∀ i y, (grading p).mon w i y → decode p w i=y := by
  rintro _ _ ⟨a,b,c,d,e,rfl,rfl,rfl⟩
  have hb : b<29 := by omega
  have hc : c<22 := by omega
  have hd : d<18 := by omega
  unfold decode
  simp only [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hb,
    Nat.add_mul_div_left _ _ (by decide : 0<29),Nat.div_eq_of_lt hb,zero_add,
    Nat.mod_eq_of_lt hc,Nat.add_mul_div_left _ _ (by decide : 0<22),Nat.div_eq_of_lt hc,
    Nat.mod_eq_of_lt hd,Nat.add_mul_div_left _ _ (by decide : 0<18),Nat.div_eq_of_lt hd]
  rw [show (2*a+3*b+4*c+5*d+15*e-(3*b+4*c+5*d+15*e))/2=a by omega]

def passes (k n w : ℕ) (e : Term) :=
  decide (w≤85) && Code.test k n w (Expr.run k stamp e)

lemma checked [CharP F 17] {k n w : ℕ} {e : Term} (h : passes k n w e=true) (p : Slot → F) :
    Expr.ev p e=0 := by
  rw [passes,Bool.and_eq_true,decide_eq_true_eq] at h
  exact Code.sound (Expr.good p (grading p) k stamp (generates p) e) h.2 _ (decode_ok p w h.1)

lemma eq_of_check [CharP F 17] {k n w : ℕ} {e f : Term}
    (h : passes k n w (e+16*f)=true) (p : Slot → F) : Expr.ev p e=Expr.ev p f := by
  have he := checked h p
  have h17 : (17:F)=0 := by exact_mod_cast CharP.cast_eq_zero _ 17
  change Expr.ev p e+((16:ℕ):F)*Expr.ev p f=0 at he
  rw [Nat.cast_ofNat] at he
  linear_combination he-(Expr.ev p f)*h17
end MF01.LastGate.Ten17.Slice
