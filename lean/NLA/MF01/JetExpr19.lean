import NLA.MF01.JetRadix19

open Polynomial
namespace MF01.JetRadix

def Mon.plus (x y : Mon) : Mon := ⟨x.t+y.t,x.a+y.a,x.b+y.b,x.z+y.z⟩
def pair (x y : Mon × ℤ) := (x.1.plus y.1,x.2*y.2)
def times (f g : Terms) := f.flatMap fun x => g.map (pair x)

lemma weight_pair (x y : Mon × ℤ) : weight (pair x y).1=weight x.1+weight y.1 := by
  simp only [weight,pair,Mon.plus];omega

lemma key_pair (x y : Mon × ℤ) : key (pair x y).1=key x.1+key y.1 := by
  simp only [key,pair,Mon.plus];omega

lemma good_times {n m : ℕ} {f g : Terms} (h : good n f=true) (j : good m g=true) :
    good (n+m) (times f g)=true := by
  simp only [good,List.all_eq_true,beq_iff_eq] at *
  intro u hu
  obtain ⟨x,hx,hu⟩ := List.mem_flatMap.mp hu
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hu
  rw [weight_pair,h x hx,j y hy]

lemma pack_append (B : ℤ) (f g : Terms) : pack B (f++g)=pack B f+pack B g := by
  induction f with
  | nil => simp [pack]
  | cons x f ih => simp [pack,ih,add_assoc]

lemma mass_append (f g : Terms) : mass (f++g)=mass f+mass g := by
  induction f with
  | nil => simp [mass]
  | cons x f ih => simp [mass,ih,add_assoc]

lemma pack_times (B : ℤ) (f g : Terms) : pack B (times f g)=pack B f*pack B g := by
  have hp (x : Mon × ℤ) :
      pack B (g.map (pair x))= x.2*B^(key x.1)*pack B g := by
    induction g with
    | nil => simp [pack]
    | cons y g ih =>
      rw [List.map_cons,pack,ih,pack,key_pair,pow_add]
      simp only [pair]
      ring
  induction f with
  | nil => simp [times,pack]
  | cons x f ih =>
    rw [show times (x::f) g=g.map (pair x)++times f g by rfl,pack_append,hp,ih,pack,add_mul]

lemma mass_times (f g : Terms) : mass (times f g)=mass f*mass g := by
  have hp (x : Mon × ℤ) : mass (g.map (pair x))=x.2.natAbs*mass g := by
    induction g with
    | nil => simp [mass]
    | cons y g ih =>
      rw [List.map_cons,mass,ih,mass]
      simp only [pair,Int.natAbs_mul,mul_add]
  induction f with
  | nil => simp [times,mass]
  | cons x f ih =>
    rw [show times (x::f) g=g.map (pair x)++times f g by rfl,mass_append,hp,ih,mass,add_mul]

variable {R : Type*} [CommRing R] (z a b : R)
lemma eval_append (f g : Terms) :
    eval z a b (f++g)=eval z a b f+eval z a b g := by
  induction f with
  | nil => simp [eval]
  | cons x f ih => simp [eval,ih,add_assoc]

lemma eval_times (f g : Terms) :
    eval z a b (times f g)=eval z a b f*eval z a b g := by
  have hp (x : Mon × ℤ) : eval z a b (g.map (pair x))=
      monomial x.1.t (val z a b x.1*(x.2:R))*eval z a b g := by
    induction g with
    | nil => simp [eval]
    | cons y g ih =>
      rw [List.map_cons,eval,ih,eval,mul_add,monomial_mul_monomial]
      simp only [pair,val,Mon.plus,pow_add,Int.cast_mul]
      congr 2
      ring
  induction f with
  | nil => simp [times,eval]
  | cons x f ih =>
    rw [show times (x::f) g=g.map (pair x)++times f g by rfl,eval_append,hp,ih,eval,add_mul]

inductive Expr : ℕ → Type
  | leaf (n : ℕ) (f : Terms) : Expr n
  | add {n : ℕ} (p q : Expr n) : Expr n
  | mul {n m : ℕ} (p : Expr n) (q : Expr m) : Expr (n+m)

namespace Expr
def flat : {n : ℕ} → Expr n → Terms
  | _,leaf _ f => f
  | _,add f g => flat f ++ flat g
  | _,mul f g => times (flat f) (flat g)

def code (B : ℤ) : {n : ℕ} → Expr n → ℤ
  | _,leaf _ f => pack B f
  | _,add f g => code B f + code B g
  | _,mul f g => code B f * code B g

def bound : {n : ℕ} → Expr n → ℕ
  | _,leaf _ f => mass f
  | _,add f g => bound f+bound g
  | _,mul f g => bound f*bound g

def ok : {n : ℕ} → Expr n → Bool
  | _,leaf n f => good n f
  | _,add f g => ok f && ok g
  | _,mul f g => ok f && ok g

noncomputable def atPoint : {n : ℕ} → Expr n → R[X]
  | _,leaf _ f => eval z a b f
  | _,add f g => atPoint f+atPoint g
  | _,mul f g => atPoint f*atPoint g

variable {n : ℕ}

lemma good_flat {e : Expr n} (h : e.ok=true) : good n e.flat=true := by
  induction e with
  | leaf => exact h
  | add p q ip iq =>
    simp only [ok,Bool.and_eq_true] at h
    simp only [flat,good,List.all_append,Bool.and_eq_true]
    exact ⟨ip h.1,iq h.2⟩
  | mul p q ip iq =>
    simp only [ok,Bool.and_eq_true] at h
    exact good_times (ip h.1) (iq h.2)

lemma bound_flat (e : Expr n) : mass e.flat=e.bound := by
  induction e with
  | leaf => rfl
  | add _ _ hp hq => rw [flat,mass_append,hp,hq,bound]
  | mul _ _ hp hq => rw [flat,mass_times,hp,hq,bound]

lemma code_flat (B : ℤ) (e : Expr n) : pack B e.flat=e.code B := by
  induction e with
  | leaf => rfl
  | add _ _ hp hq => rw [flat,pack_append,hp,hq,code]
  | mul _ _ hp hq => rw [flat,pack_times,hp,hq,code]

lemma at_flat (e : Expr n) : eval z a b e.flat=atPoint z a b e := by
  induction e with
  | leaf => rfl
  | add _ _ hp hq => rw [flat,eval_append,hp,hq,atPoint]
  | mul _ _ hp hq => rw [flat,eval_times,hp,hq,atPoint]

def test (B l : ℕ) (e f : Expr n) :=
  n≤27 && e.ok && f.ok && e.bound+f.bound < B &&
    (e.code B-f.code B) % ((B:ℤ)^(112*l)) == 0

theorem sound {B l : ℕ} {e f : Expr n} (h : test B l e f=true) (i : ℕ) (hi : i<l) :
    (atPoint z a b e).coeff i=(atPoint z a b f).coeff i := by
  simp only [test,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at h
  obtain ⟨⟨⟨⟨hn,he⟩,hf⟩,hb⟩,hh⟩ := h
  rw [← at_flat,← at_flat]
  apply trunc z a b (B:=(B:ℤ)) hn (good_flat he) (good_flat hf) _ _ i hi
  · rwa [bound_flat,bound_flat,Int.natAbs_natCast]
  · rw [code_flat,code_flat]
    exact Int.dvd_of_emod_eq_zero hh

end Expr
end MF01.JetRadix
