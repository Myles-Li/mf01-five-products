import NLA.MF01.HighRows7

/-! Each obstruction is homogeneous and its zero set descends along
an injective ring map. This also covers non-field valuation rings. -/
namespace MF01.Whole7
open Terms19 (Point Mon)
variable {R T : Type*} [CommRing R] [CommRing T]

def stretch (q : R) (x : Point R) : Point R :=
  ⟨q*x.y,q*x.z,q^2*x.w,q^3*x.a,q^4*x.b⟩

def send (φ : R →+* T) (x : Point R) : Point T :=
  ⟨φ x.y,φ x.z,φ x.w,φ x.a,φ x.b⟩

lemma val_stretch (q : R) (x : Point R) (u : Mon) :
    val (stretch q x) u = q^(weight u) * val x u := by
  simp only [val,stretch,weight,mul_pow,pow_add,pow_mul]
  ring

lemma eval_stretch (q : R) (x : Point R) {n : ℕ} {f : Terms} (h : good n f = true) :
    eval (stretch q x) f = q^n * eval x f := by
  induction f with
  | nil => simp [eval]
  | cons t ts ih =>
    simp only [good,List.all_cons,Bool.and_eq_true,beq_iff_eq] at h
    rw [eval,eval,ih h.2,val_stretch,h.1,mul_add,mul_assoc]

lemma eval_send (φ : R →+* T) (x : Point R) (f : Terms) :
    eval (send φ x) f = φ (eval x f) := by
  induction f with
  | nil => simp [eval]
  | cons t ts ih =>
    rw [eval,eval,ih]
    simp only [val,send,map_add,map_mul,map_pow,map_intCast]

noncomputable def value (x : Point R) (v : Vec) (n : ℕ) : R :=
  (layer v n).atPoint x

def Zeros (x : Point R) : Prop :=
  value x raw.j 9 = 0 ∧ value x raw.g 17 = 0 ∧ value x raw.g 18 = 0 ∧
  value x raw.g 19 = 0 ∧ value x raw.e 21 = 0 ∧ value x raw.e 25 = 0

lemma value_send (φ : R →+* T) (x : Point R) (v : Vec) (n : ℕ) :
    value (send φ x) v n = φ (value x v n) := by
  simp only [value,← Expr.at_flat,eval_send]

lemma zeros_pull (φ : R →+* T) (hi : Function.Injective φ) {x : Point R}
    (h : Zeros (send φ x)) : Zeros x := by
  simpa only [Zeros,value_send,map_eq_zero_iff φ hi] using h

lemma value_stretch (q : R) {x : Point R} {v : Vec} {n : ℕ}
    (h : value x v n = 0) (hh : (layer v n).ok = true) :
    value (stretch q x) v n = 0 := by
  simp only [value,← Expr.at_flat] at h ⊢
  rw [eval_stretch q _ (Expr.good_flat hh),h,mul_zero]

set_option maxRecDepth 16000 in
lemma Zeros.stretch_by {x : Point R} (h : Zeros x) (q : R) :
    Zeros (stretch q x) := by
  obtain ⟨a,b,c,d,e,f⟩ := h
  exact ⟨value_stretch q a (by decide +kernel),value_stretch q b (by decide +kernel),
    value_stretch q c (by decide +kernel),value_stretch q d (by decide +kernel),
    value_stretch q e (by decide +kernel),value_stretch q f (by decide +kernel)⟩

end MF01.Whole7
