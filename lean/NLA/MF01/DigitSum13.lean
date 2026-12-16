import NLA.MF01.Digits13

/-! A sum of terms, evaluated either as an integer or through an
arbitrary function on the exponents. The latter need not be multiplicative. -/
namespace MF01.Digits13
variable {F : Type*} [Field F] [CharP F 13] {B : ℕ}

inductive Sum (B : ℕ) : ℕ → ℕ → ((ℕ → F) → F) → Prop
  | term (a i : ℕ) : Sum B a (a*B^i) (fun f => (a:F)*f i)
  | add {a b m n : ℕ} {u v : (ℕ → F) → F} :
      Sum B a m u → Sum B b n v → Sum B (a+b) (m+n) (fun f => u f+v f)

namespace Sum
variable {m n : ℕ} {u : (ℕ → F) → F}

omit [CharP F 13] in
lemma split (h : Sum B m n u) :
    ∃ a r s v, a≤m ∧ r≤m ∧ n=a+B*s ∧ Sum B r s v ∧
      ∀ f : ℕ → F, u f=(a:F)*f 0+v (fun i => f (i+1)) := by
  induction h with
  | term a i =>
    cases i with
    | zero =>
      exact ⟨a,0,0*B^0,_,le_rfl,Nat.zero_le _,by simp,Sum.term 0 0,by simp⟩
    | succ i =>
      exact ⟨0,a,a*B^i,_,Nat.zero_le _,le_rfl,by rw [pow_succ];ring,Sum.term a i,by simp⟩
  | add _ _ ih ik =>
    obtain ⟨a,r,s,v,ha,hr,he,hv,hf⟩ := ih
    obtain ⟨b,t,z,w,hb,ht,hg,hw,hh⟩ := ik
    refine ⟨a+b,r+t,s+z,_,Nat.add_le_add ha hb,Nat.add_le_add hr ht,?_,hv.add hw,?_⟩
    · rw [he,hg];ring
    intro f
    simp only [hf,hh,Nat.cast_add]
    ring

omit [CharP F 13] in
lemma empty (h : Sum B m n u) (hb : 0<B) (he : n=0) (f : ℕ → F) : u f=0 := by
  induction h with
  | term a i =>
    have hz := (mul_eq_zero.mp he).resolve_right (pow_ne_zero i hb.ne')
    simp [hz]
  | add _ _ ih ik => simp only [ih (by omega),ik (by omega),add_zero]

lemma vanishing {k j q : ℕ} (hk : 1<2^k) (h : Sum (2^k) m n u)
    (hm : m<2^k) (hn : n=13*q) (ht : q &&& mask k j=q) (f : ℕ → F) : u f=0 := by
  induction j generalizing u m n q f with
  | zero =>
    have hz : q=0 := by
      simpa only [mask,pow_zero,tsub_self,Nat.zero_div,zero_mul,Nat.and_zero] using ht.symm
    exact h.empty (by omega) (by rw [hn,hz,mul_zero]) f
  | succ j ih =>
    obtain ⟨a,r,s,v,ha,hr,he,hv,hf⟩ := h.split
    obtain ⟨h0,h1,h2⟩ := peel hk (ha.trans_lt hm) ht (he.symm.trans hn)
    rw [hf,ih hv (hr.trans_lt hm) h1 h2,(CharP.cast_eq_zero_iff F 13 a).mpr h0,
      zero_mul,add_zero]

theorem sound {k j : ℕ} (hk : 1<2^k) (h : Sum (2^k) m n u)
    (hm : m<2^k) (ht : passes k j n=true) (f : ℕ → F) : u f=0 := by
  simp only [passes,Bool.and_eq_true,decide_eq_true_eq] at ht
  exact vanishing hk h hm ht.1 ht.2 f

end Sum
end MF01.Digits13
