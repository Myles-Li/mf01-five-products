import NLA.MF01.DigitSum13

/-! Weighted homogeneity saves at least one radix. Different weight spaces
can use different encodings of their monomials. -/
namespace MF01.Digits13.Weighted
variable {F : Type*} [Field F]

structure Grading (F : Type*) [Field F] where
  mon : ℕ → ℕ → F → Prop
  one : mon 0 0 1
  times : ∀ {w i a t j b}, mon w i a → mon t j b → mon (w+t) (i+j) (a*b)

inductive Terms (G : Grading F) (B : ℕ) (w : ℕ) : ℕ → ℕ → F → Prop
  | empty : Terms G B w 0 0 0
  | term (a i : ℕ) {y : F} : G.mon w i y → Terms G B w a (a*B^i) ((a:F)*y)
  | add {a b m n : ℕ} {u v : F} : Terms G B w a m u → Terms G B w b n v →
      Terms G B w (a+b) (m+n) (u+v)

namespace Terms
variable {G : Grading F} {B w t a b m n : ℕ} {u v : F}

lemma mul (h : Terms G B w a m u) (g : Terms G B t b n v) :
    Terms G B (w+t) (a*b) (m*n) (u*v) := by
  induction h with
  | empty => simp only [zero_mul]; exact empty
  | @term c i x hx =>
    induction g with
    | empty => simp only [mul_zero]; exact empty
    | @term d j y hy =>
      convert Terms.term (G:=G) (B:=B) (c*d) (i+j) (G.times hx hy) using 1
      · rw [pow_add];ring
      · rw [Nat.cast_mul];ring
    | add _ _ ih ik =>
      simp only [mul_add]
      exact ih.add ik
  | add _ _ ih ik =>
    simp only [add_mul]
    exact ih.add ik

lemma change_zero (h : Terms G B w a m u) (ha : a=0) (t : ℕ) : Terms G B t a m u := by
  induction h with
  | empty => exact empty
  | term a i _ => simp only [ha,Nat.cast_zero,zero_mul]; exact empty
  | add _ _ ih ik => exact (ih (by omega)).add (ik (by omega))

lemma encode (h : Terms G B w a m u) (f : ℕ → F)
    (hf : ∀ i y, G.mon w i y → f i=y) :
    ∃ g : (ℕ → F) → F, Sum B a m g ∧ g f=u := by
  induction h with
  | empty =>
    refine ⟨fun f => (0:ℕ)*f 0,?_,by simp⟩
    simpa only [zero_mul] using (Sum.term (F:=F) (B:=B) 0 0)
  | @term c i y hy => exact ⟨_,Sum.term c i,congrArg (fun z => (c:F)*z) (hf i y hy)⟩
  | add _ _ ih ik =>
    obtain ⟨g,hg,eg⟩ := ih
    obtain ⟨k,hk,ek⟩ := ik
    exact ⟨_,hg.add hk,by simp only [eg,ek]⟩

end Terms

structure Cell where
  wt : ℕ
  mass : ℕ
  code : ℕ
  valid : Bool

def plus (r s : Cell) : Cell :=
  ⟨if r.mass=0 then s.wt else r.wt,r.mass+s.mass,r.code+s.code,
    r.valid && s.valid && decide (r.mass=0 ∨ s.mass=0 ∨ r.wt=s.wt)⟩

def times (r s : Cell) : Cell :=
  ⟨r.wt+s.wt,r.mass*s.mass,r.code*s.code,r.valid && s.valid⟩

def Good (G : Grading F) (B : ℕ) (r : Cell) (u : F) :=
  r.valid=true → Terms G B r.wt r.mass r.code u

variable {G : Grading F} {B : ℕ} {u v : F} {r s : Cell}

lemma Good.add (hr : Good G B r u) (hs : Good G B s v) :
    Good G B (plus r s) (u+v) := by
  intro h
  simp only [plus,Bool.and_eq_true,decide_eq_true_eq] at h ⊢
  have h₁ := hr h.1.1
  have h₂ := hs h.1.2
  split
  · rename_i hz;exact (h₁.change_zero hz _).add h₂
  rename_i hn
  rcases h.2 with he | he | he
  · exact (hn he).elim
  · exact h₁.add (h₂.change_zero he _)
  rw [he] at h₁ ⊢
  exact h₁.add h₂

lemma Good.mul (hr : Good G B r u) (hs : Good G B s v) :
    Good G B (times r s) (u*v) := by
  intro h
  simp only [times,Bool.and_eq_true] at h
  exact (hr h.1).mul (hs h.2)

def check (k n w : ℕ) (r : Cell) :=
  r.valid && decide (r.wt=w) && decide (1<2^k) &&
    decide (r.mass<2^k) && passes k n r.code

theorem Good.vanish [CharP F 13] {k n w : ℕ} (h : Good G (2^k) r u)
    (ht : check k n w r=true) (f : ℕ → F) (hf : ∀ i y, G.mon w i y → f i=y) :
    u=0 := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq] at ht
  obtain ⟨⟨⟨⟨hv,hw⟩,hk⟩,hm⟩,hc⟩ := ht
  subst w
  obtain ⟨g,hg,eg⟩ := (h hv).encode f hf
  exact eg.symm.trans (hg.sound hk hm hc _)

end MF01.Digits13.Weighted
