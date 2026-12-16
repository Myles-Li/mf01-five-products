import NLA.MF01.JetCompact19

namespace MF01.JetRadix.Compact

lemma slot_pair (x y : Mon × ℤ) : slot (pair x y).1=slot x.1+slot y.1 := by
  simp only [slot,pair,Mon.plus];omega

lemma pack_append (B : ℤ) (f g : Terms) : pack B (f++g)=pack B f+pack B g := by
  induction f with
  | nil => simp [pack]
  | cons x f ih => simp [pack,ih,add_assoc]

lemma pack_times (B : ℤ) (f g : Terms) : pack B (times f g)=pack B f*pack B g := by
  have hp (x : Mon × ℤ) :
      pack B (g.map (pair x))= x.2*B^(slot x.1)*pack B g := by
    induction g with
    | nil => simp [pack]
    | cons y g ih =>
      rw [List.map_cons,pack,ih,pack,slot_pair,pow_add]
      simp only [pair]
      ring
  induction f with
  | nil => simp [times,pack]
  | cons x f ih =>
    rw [show times (x::f) g=g.map (pair x)++times f g by rfl,pack_append,hp,ih,pack,add_mul]


def digits (B : ℤ) : Terms → List ℤ
  | [] => []
  | t::ts => place (t.2*B^(t.1.a+20*t.1.b)) t.1.t (digits B ts)

def fastPack (B : ℤ) (f : Terms) := horner (B^42) (digits B f)

lemma pack_eq (B : ℤ) (f : Terms) : fastPack B f=pack B f := by
  unfold fastPack
  induction f with
  | nil => rfl
  | cons t ts ih =>
    rw [digits,place_value,ih,pack,slot,mul_assoc,← pow_mul,← pow_add]

open Expr
def code (B : ℤ) : {n : ℕ} → Expr n → ℤ
  | _,leaf _ f => fastPack B f
  | _,add f g => code B f + code B g
  | _,mul f g => code B f * code B g

variable {n : ℕ}

lemma code_flat (B : ℤ) (e : Expr n) : pack B e.flat=code B e := by
  induction e with
  | leaf => exact (pack_eq _ _).symm
  | add _ _ hp hq => rw [flat,pack_append,hp,hq,code]
  | mul _ _ hp hq => rw [flat,pack_times,hp,hq,code]

def valid (B : ℕ) (e f : Expr n) := n≤19 && e.ok && f.ok && e.bound+f.bound < B

def digits_ok (B l : ℕ) (e f : Expr n) :=
    (code B e-code B f) % ((B:ℤ)^(42*l)) == 0

lemma accepted {B l : ℕ} {e f : Expr n}
    (hv : valid B e f=true) (hd : digits_ok B l e f=true) : Expr.fast B l e f=true := by
  simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at hv
  obtain ⟨⟨⟨hn,he⟩,hf⟩,hb⟩ := hv
  rw [digits_ok,beq_iff_eq,← code_flat,← code_flat] at hd
  rw [Expr.fast_eq]
  simp only [Expr.test,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq]
  refine ⟨⟨⟨⟨by omega,he⟩,hf⟩,hb⟩,?_⟩
  rw [← Expr.code_flat,← Expr.code_flat]
  apply Int.emod_eq_zero_of_dvd
  apply restore hn (good_flat he) (good_flat hf)
  · rwa [bound_flat,bound_flat,Int.natAbs_natCast]
  exact Int.dvd_of_emod_eq_zero hd

end MF01.JetRadix.Compact
