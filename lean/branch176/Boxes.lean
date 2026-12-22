import Radix
namespace MF01.Fibre
variable {F : Type*} [Field F] {p : Pt F}
set_option maxHeartbeats 1200000

def line (w : D) : ℕ → ℕ
  | 0 => 1
  | n+1 => line w n + B^(key w*(n+1))

def scale (w : D) (n : ℕ) : D := ⟨w.z*n,w.c*n,w.d*n,w.e*n,w.g*n⟩

lemma line_good (p : Pt F) (w : D) (n : ℕ) :
    ∃ v, Good p ⟨scale w n,n+1,line w n⟩ v := by
  induction n with
  | zero =>
    have ht : atom 1 zero=⟨scale w 0,0+1,line w 0⟩ := by
      simp [atom,zero,scale,line,key]
    rw [← ht]
    exact ⟨_,Good.mon 1 zero⟩
  | succ n ih =>
    obtain ⟨v,hv⟩ := ih
    have ht : add ⟨scale w n,n+1,line w n⟩ (atom 1 (scale w (n+1)))=
        ⟨scale w (n+1),n+1+1,line w (n+1)⟩ := by
      have hk : key (scale w (n+1)) = key w*(n+1) := by simp only [key,scale]; ring
      simp only [line,atom,add,hk,one_mul]
      simp only [mx,scale,mul_add,mul_one,
        max_eq_right (Nat.le_add_right _ _)]
    rw [← ht]
    exact ⟨_,hv.plus (.mon _ _)⟩

def volume (w : D) := 15*(w.z+1)*(w.c+1)*(w.d+1)*(w.e+1)*(w.g+1)
def cover (w : D) :=
  15*line ⟨1,0,0,0,0⟩ w.z * line ⟨0,1,0,0,0⟩ w.c * line ⟨0,0,1,0,0⟩ w.d *
    line ⟨0,0,0,1,0⟩ w.e * line ⟨0,0,0,0,1⟩ w.g

lemma cover_good (p : Pt F) (w : D) :
    ∃ v, Good p ⟨w,volume w,cover w⟩ v := by
  obtain ⟨_,a⟩ := line_good p ⟨1,0,0,0,0⟩ w.z
  obtain ⟨_,b⟩ := line_good p ⟨0,1,0,0,0⟩ w.c
  obtain ⟨_,c⟩ := line_good p ⟨0,0,1,0,0⟩ w.d
  obtain ⟨_,d⟩ := line_good p ⟨0,0,0,1,0⟩ w.e
  obtain ⟨_,e⟩ := line_good p ⟨0,0,0,0,1⟩ w.g
  have h := (((((Good.mon (p:=p) 15 zero).times a).times b).times c).times d).times e
  simp only [mul,inc,atom,zero,key,scale,zero_mul,one_mul,zero_add,add_zero] at h
  exact ⟨_,h⟩

def data (w : D) (n : ℕ) : Cell := ⟨w,volume w,n⟩
def safe (r : Cell) : Bool := decide (r.code &&& cover r.w = r.code ∧ volume r.w ≤ r.mass)
def Rep (p : Pt F) (r : Cell) (u : F) : Prop :=
  ∃ m, m ≤ r.mass ∧ Good p ⟨r.w,m,r.code⟩ u

lemma read (p : Pt F) (r : Cell) (h : safe r=true) : ∃ u, Rep p r u := by
  obtain ⟨_,hv⟩ := cover_good p r.w
  obtain ⟨hm,hn⟩ := of_decide_eq_true h
  obtain ⟨m,u,hu,he⟩ := hv.select _ hm
  exact ⟨u,m,hu.trans hn,he⟩

variable {r s : Cell} {u v : F}
lemma Rep.of_good (h : Good p r u) : Rep p r u := ⟨_,le_rfl,h⟩
lemma Rep.sum (h : Rep p r u) (k : Rep p s v) : Rep p (add r s) (u+v) := by
  obtain ⟨m,hm,hg⟩ := h
  obtain ⟨n,hn,he⟩ := k
  exact ⟨_,Nat.add_le_add hm hn,hg.plus he⟩
lemma Rep.prod (h : Rep p r u) (k : Rep p s v) : Rep p (mul r s) (u*v) := by
  obtain ⟨m,hm,hg⟩ := h
  obtain ⟨n,hn,he⟩ := k
  exact ⟨_,Nat.mul_le_mul hm hn,hg.times he⟩
lemma num (p : Pt F) (n : ℕ) : Rep p (atom n zero) (n:F) := by
  simpa only [ev,zero,pow_zero,mul_one] using Rep.of_good (Good.mon (p:=p) n zero)
lemma Rep.vanish [CharP F 13] (h : Rep p r u) {n} (ht : check n r=true) : u=0 := by
  obtain ⟨m,hm,hg⟩ := h
  refine hg.vanish (n:=n) ?_
  simp only [check,Bool.and_eq_true,decide_eq_true_eq] at ht ⊢
  exact ⟨⟨ht.1.1,hm.trans_lt ht.1.2⟩,ht.2⟩

lemma Rep.reduce [CharP F 13] (h : Rep p r u) (s : Cell) {n} (hs : safe s=true)
    (ht : check n (add r (mul (atom 12 zero) s))=true) : Rep p s u := by
  obtain ⟨v,hv⟩ := read p s hs
  have he := (h.sum ((num p 12).prod hv)).vanish ht
  have hh : (↑(12:ℕ):F) = -1 := by
    apply eq_neg_of_add_eq_zero_left
    rw [← Nat.cast_succ]
    exact CharP.cast_eq_zero F 13
  rw [hh,neg_one_mul,← sub_eq_add_neg,sub_eq_zero] at he
  exact he.symm ▸ hv
end MF01.Fibre
