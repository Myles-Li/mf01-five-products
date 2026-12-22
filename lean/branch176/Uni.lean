import Boxes
import Denominators

/-! One-dimensional version of the same integer digit test.
Each input is a polynomial of degree below 20,000 packed in base 2^56. -/
namespace MF01.Fibre.Uni
open Digits13
variable {F : Type*} [Field F] {s u v : F} {a b c d : ℕ}
set_option maxHeartbeats 1800000

def pt (s : F) : Pt F := ⟨s,0,0,0,0⟩
def U (s : F) (a b : ℕ) (v : F) :=
  ∃ i, Rep (pt s) ⟨⟨i,0,0,0,0⟩,a,b⟩ v

lemma U.add (h : U s a b u) (k : U s c d v) : U s (a+c) (b+d) (u+v) := by
  obtain ⟨i,h⟩ := h
  obtain ⟨j,k⟩ := k
  exact ⟨max i j,h.sum k⟩
lemma U.mul (h : U s a b u) (k : U s c d v) : U s (a*c) (b*d) (u*v) := by
  obtain ⟨i,h⟩ := h
  obtain ⟨j,k⟩ := k
  exact ⟨i+j,h.prod k⟩
lemma U.const (s : F) (a : ℕ) : U s a a (a:F) := by
  refine ⟨0,?_⟩
  simpa only [atom,zero,key,mul_zero,add_zero,pow_zero,mul_one] using num (pt s) a
lemma U.arg (s : F) : U s 1 B s := by
  refine ⟨1,?_⟩
  simpa only [atom,key,pt,ev,mul_zero,add_zero,pow_zero,pow_one,one_mul,mul_one,Nat.cast_one]
    using Rep.of_good (Good.mon (p:=pt s) 1 ⟨1,0,0,0,0⟩)
lemma U.widen (h : U s a b u) (he : a ≤ c) : U s c b u := by
  obtain ⟨i,m,hm,hg⟩ := h
  exact ⟨i,m,hm.trans he,hg⟩

lemma encode {r : Cell} (h : Good (pt s) r u) (hz : r.w.c+r.w.d+r.w.e+r.w.g=0) :
    ∃ f : (ℕ → F) → F, Sum B r.mass r.code f ∧ f (fun i => s^i)=u := by
  induction h with
  | mon n w =>
    refine ⟨_,Sum.term n (key w),?_⟩
    simp only [atom] at hz
    simp only [key,ev,pt,show w.c=0 by omega,show w.d=0 by omega,
      show w.e=0 by omega,show w.g=0 by omega,mul_zero,add_zero,pow_zero,mul_one]
  | plus _ _ ih ik =>
    simp only [Fibre.add,mx] at hz
    obtain ⟨f,hf,ef⟩ := ih (by omega)
    obtain ⟨g,hg,eg⟩ := ik (by omega)
    exact ⟨_,hf.add hg,by simp only [ef,eg]⟩

def cap (k : ℕ) := (B^k-1)/(B-1)*15
def ok (n : ℕ) := decide (n &&& cap 20000 = n)

def value (x : F) : ℕ → ℕ → F
  | 0, _ => 0
  | k+1, n => ((n%B:ℕ):F)+x*value x k (n/B)
def val (x : F) (n : ℕ) := value x 20000 n

lemma capStep (n : ℕ) : cap (n+1)=15+B*cap n := by
  have hb : 1<B := by decide
  have he : B^(n+1)-1=(1+B*((B^n-1)/(B-1)))*(B-1) := by
    rw [add_mul,one_mul,mul_assoc,geom_nat hb,Nat.mul_sub_one,pow_succ']
    have hle : B≤B*B^n := Nat.le_mul_of_pos_right _ (by positivity)
    omega
  rw [cap,cap,he,Nat.mul_div_cancel _ (by omega),add_mul,one_mul,mul_assoc]

lemma U.value (s : F) (k n : ℕ) (hn : n &&& cap k=n) :
    U s (k*15) n (Uni.value s k n) := by
  induction k generalizing n with
  | zero =>
    have hz : n=0 := by simpa [cap] using hn.symm
    subst n
    simpa only [Nat.cast_zero,zero_mul,Uni.value] using U.const s 0
  | succ k ih =>
    rw [capStep] at hn
    have hm := congrArg (fun t => t % 2^56) hn
    have hd := congrArg (fun t => t / 2^56) hn
    rw [Nat.and_mod_two_pow] at hm
    rw [and_div] at hd
    change n%B &&& ((15+B*cap k)%B)=n%B at hm
    change n/B &&& ((15+B*cap k)/B)=n/B at hd
    rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (by decide : 15<B)] at hm
    rw [Nat.add_mul_div_left _ _ (by decide : 0<B),Nat.div_eq_of_lt (by decide : 15<B),zero_add] at hd
    have hh := Nat.and_le_right (n:=n%B) (m:=15)
    rw [hm] at hh
    have ht := (U.const s (n%B)).add ((U.arg s).mul (ih _ hd))
    rw [Nat.mod_add_div,one_mul] at ht
    rw [Uni.value]
    exact ht.widen (by omega)
lemma read (s : F) (n : ℕ) (h : ok n=true) : U s 300000 n (val s n) :=
  U.value s 20000 n (of_decide_eq_true h)

def test (a b : ℕ) := decide (a<B) && passes 56 40000 b
lemma U.vanish [CharP F 13] (h : U s a b u) (ht : test a b=true) : u=0 := by
  obtain ⟨i,m,hm,hg⟩ := h
  obtain ⟨f,hf,he⟩ := encode hg rfl
  simp only [test,Bool.and_eq_true,decide_eq_true_eq] at ht
  exact he.symm.trans (hf.sound (k:=56) (j:=40000) (by decide) (hm.trans_lt ht.1) ht.2 _)

variable [CharP F 13]
lemma U.same (h : U s a b u) (k : U s c d v)
    (ht : test (a+12*c) (b+12*d)=true) : u=v := by
  have he := (h.add ((U.const s 12).mul k)).vanish ht
  have hn : (↑(12:ℕ):F) = -1 := by
    apply eq_neg_of_add_eq_zero_left
    rw [← Nat.cast_succ]
    exact CharP.cast_eq_zero F 13
  rwa [hn,neg_one_mul,← sub_eq_add_neg,sub_eq_zero] at he

def congrTest (a b m q r : ℕ) :=
  test (a+300000*300000+12*300000) (b+q*m+12*r)
lemma U.modulo (h : U s a b u) {m q r : ℕ} (hm : U s 300000 m 0)
    (hq : ok q=true) (hr : ok r=true) (ht : congrTest a b m q r=true) :
    u=val s r := by
  have he := (h.add ((read s q hq).mul hm)).same (read s r hr) ht
  simpa only [mul_zero,add_zero] using he

def pack : List ℕ → ℕ
  | [] => 0
  | n::ns => n+B*pack ns
def mass : List ℕ → ℕ
  | [] => 0
  | n::ns => n+mass ns
omit [CharP F 13] in
lemma U.horner (s : F) (l : List ℕ) : U s (mass l) (pack l) (Fibre.horner s l) := by
  induction l with
  | nil => simpa only [Nat.cast_zero,mass,pack,Fibre.horner] using U.const s 0
  | cons n ns ih =>
    simpa only [mass,pack,Fibre.horner,one_mul] using (U.const s n).add ((U.arg s).mul ih)
end MF01.Fibre.Uni
