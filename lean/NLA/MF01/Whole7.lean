import NLA.MF01.Terms19
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.LinearCombination

/-! Signed coefficient identities for the characteristic-zero equations.
The five weights are 1,1,2,3,4. All weights and the no-carry condition
are checked for both sides before using equality of the packed integers. -/
namespace MF01.Whole7
open Terms19 (Mon Point)
abbrev Terms := List (Mon × ℤ)
def weight (u : Mon) := u.y+u.z+2*u.w+3*u.a+4*u.b
def key (u : Mon) := u.z+26*(u.w+13*(u.a+9*u.b))
def decode (n j : ℕ) : Mon :=
  let a := j%26
  let b := j/26%13
  let c := j/26/13%9
  let d := j/26/13/9
  ⟨n-(a+2*b+3*c+4*d),a,b,c,d⟩

lemma decode_key {u : Mon} {n : ℕ} (hn : n≤25) (hu : weight u=n) :
    decode n (key u)=u ∧ key u < 21294 := by
  rcases u with ⟨z,a,b,c,d⟩
  simp only [weight,decode,key,Mon.mk.injEq] at *
  have ha : a < 26 := by omega
  have hb : b < 13 := by omega
  have hc : c < 9 := by omega
  have pa : (a+26*(b+13*(c+9*d)))/26=b+13*(c+9*d) := by
    rw [Nat.add_mul_div_left _ _ (by decide),Nat.div_eq_of_lt ha,zero_add]
  have pb : (b+13*(c+9*d))/13=c+9*d := by
    rw [Nat.add_mul_div_left _ _ (by decide),Nat.div_eq_of_lt hb,zero_add]
  have pc : (c+9*d)/9=d := by
    rw [Nat.add_mul_div_left _ _ (by decide),Nat.div_eq_of_lt hc,zero_add]
  rw [pa,pb,pc,Nat.add_mul_mod_self_left,Nat.add_mul_mod_self_left,Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hb,Nat.mod_eq_of_lt hc]
  omega

def pack (B : ℤ) : Terms → ℤ
  | [] => 0
  | t::ts => t.2*B^(key t.1)+pack B ts

def mass : Terms → ℕ
  | [] => 0
  | t::ts => t.2.natAbs+mass ts

def digit (j : ℕ) : Terms → ℤ
  | [] => 0
  | t::ts => (if key t.1=j then t.2 else 0)+digit j ts

def shift (B : ℤ) (j : ℕ) : Terms → ℤ
  | [] => 0
  | t::ts => (if j ≤ key t.1 then t.2*B^(key t.1-j) else 0)+shift B j ts

lemma shift_zero (B : ℤ) (f : Terms) : shift B 0 f=pack B f := by
  induction f with
  | nil => rfl
  | cons t ts ih => simp [shift,pack,ih]

lemma shift_step (B : ℤ) (j : ℕ) (f : Terms) :
    shift B j f=digit j f+B*shift B (j+1) f := by
  induction f with
  | nil => simp [shift,digit]
  | cons t ts ih =>
    rw [shift,digit,shift,ih]
    rcases lt_trichotomy (key t.1) j with h|h|h
    · rw [if_neg (by omega),if_neg (by omega),if_neg (by omega)]
      ring
    · simp [h,add_assoc]
    · rw [if_pos (by omega),if_neg (by omega),if_pos (by omega),
        show key t.1-j=key t.1-(j+1)+1 by omega,pow_succ]
      ring

lemma digit_bound (j : ℕ) (f : Terms) : (digit j f).natAbs ≤ mass f := by
  induction f with
  | nil => simp [digit,mass]
  | cons t ts ih =>
    rw [digit,mass]
    apply (Int.natAbs_add_le _ _).trans
    split <;> omega

lemma equal_digits {B : ℤ} {f g : Terms} {l : ℕ}
    (hb : mass f+mass g<B.natAbs) (h : B^l ∣ pack B f-pack B g) :
    ∀ j, j<l → digit j f=digit j g := by
  have hB : B ≠ 0 := by omega
  have step (j : ℕ) (hj : j<l)
      (hh : B^(l-j) ∣ shift B j f-shift B j g) :
      digit j f=digit j g ∧
      B^(l-(j+1)) ∣ shift B (j+1) f-shift B (j+1) g := by
    rw [shift_step,shift_step B j g,show l-j=l-(j+1)+1 by omega,pow_succ'] at hh
    obtain ⟨w,hw⟩ := hh
    have he : digit j f-digit j g=B*(B^(l-(j+1))*w-
        (shift B (j+1) f-shift B (j+1) g)) := by linear_combination hw
    have hz := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (show B ∣ digit j f-digit j g from ⟨_,he⟩)
      ((Int.natAbs_sub_le _ _).trans_lt ((Nat.add_le_add (digit_bound j f) (digit_bound j g)).trans_lt hb))
    refine ⟨sub_eq_zero.mp hz,w,?_⟩
    rw [hz] at he
    exact (sub_eq_zero.mp ((mul_eq_zero.mp he.symm).resolve_left hB)).symm
  have prev (j : ℕ) (hj : j ≤ l) : B^(l-j) ∣ shift B j f-shift B j g := by
    induction j with
    | zero => simpa only [shift_zero,Nat.sub_zero] using h
    | succ j ih => exact (step j hj (ih (by omega))).2
  exact fun j hj => (step j hj (prev j hj.le)).1

def good (n : ℕ) (f : Terms) := f.all fun t => weight t.1 == n


variable {R : Type*} [CommRing R] (x : Point R)

def val (u : Mon) := x.y^u.y*x.z^u.z*x.w^u.w*x.a^u.a*x.b^u.b
def eval : Terms → R
  | [] => 0
  | u::us => val x u.1*(u.2:R)+eval us

lemma eval_eq {n : ℕ} {f : Terms} (hn : n≤25) (hf : good n f=true) :
    eval x f = ∑ i ∈ Finset.range 21294, val x (decode n i) * (digit i f : R) := by
  induction f with
  | nil => simp [eval,digit]
  | cons t ts ih =>
    simp only [good,List.all_cons,Bool.and_eq_true,beq_iff_eq] at hf
    obtain ⟨he,hk⟩ := decode_key hn hf.1
    simp only [eval,digit,ih hf.2,Int.cast_add,mul_add,Finset.sum_add_distrib]
    refine congrArg (· + ∑ i ∈ Finset.range 21294, val x (decode n i)*(digit i ts : R)) ?_
    rw [Finset.sum_eq_single_of_mem (key t.1) (Finset.mem_range.mpr hk)]
    · simp [he]
    · intro i _ hi
      simp [Ne.symm hi]

lemma agree {n : ℕ} {f g : Terms} {B : ℤ} (hn : n≤25) (hf : good n f=true)
    (hg : good n g=true) (hb : mass f + mass g < B.natAbs) (he : pack B f = pack B g) :
    eval x f = eval x g := by
  rw [eval_eq x hn hf,eval_eq x hn hg]
  apply Finset.sum_congr rfl
  intro i hi
  rw [equal_digits (l:=21294) hb (by rw [he,sub_self];exact dvd_zero _) i (Finset.mem_range.mp hi)]

def pair (x y : Mon × ℤ) := (x.1.add y.1,x.2*y.2)
def times (f g : Terms) := f.flatMap fun x => g.map (pair x)

lemma weight_pair (x y : Mon × ℤ) : weight (pair x y).1=weight x.1+weight y.1 := by
  simp only [weight,pair,Mon.add];omega

lemma key_pair (x y : Mon × ℤ) : key (pair x y).1=key x.1+key y.1 := by
  simp only [key,pair,Mon.add];omega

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


lemma eval_append (f g : Terms) : eval x (f++g) = eval x f + eval x g := by
  induction f with
  | nil => simp [eval]
  | cons t f ih => simp [eval,ih,add_assoc]

lemma eval_times (f g : Terms) : eval x (times f g) = eval x f*eval x g := by
  have hp (t : Mon × ℤ) : eval x (g.map (pair t))=
      val x t.1 * (t.2:R) * eval x g := by
    induction g with
    | nil => simp [eval]
    | cons u g ih =>
      rw [List.map_cons,eval,ih,eval]
      simp only [pair,val,Mon.add,pow_add,Int.cast_mul];ring
  induction f with
  | nil => simp [times,eval]
  | cons t f ih =>
    rw [show times (t::f) g=g.map (pair t)++times f g by rfl,eval_append,hp,ih,eval,add_mul]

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

noncomputable def atPoint : {n : ℕ} → Expr n → R
  | _,leaf _ f => eval x f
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

lemma at_flat (e : Expr n) : eval x e.flat=atPoint x e := by
  induction e with
  | leaf => rfl
  | add _ _ hp hq => rw [flat,eval_append,hp,hq,atPoint]
  | mul _ _ hp hq => rw [flat,eval_times,hp,hq,atPoint]


def test (B : ℕ) (e f : Expr n) :=
  n≤25 && e.ok && f.ok && e.bound+f.bound < B && e.code B == f.code B

theorem sound {B : ℕ} {e f : Expr n} (h : test B e f=true) :
    atPoint x e = atPoint x f := by
  simp only [test,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at h
  obtain ⟨⟨⟨⟨hn,he⟩,hf⟩,hb⟩,hh⟩ := h
  rw [← at_flat,← at_flat]
  apply agree x (B:=(B:ℤ)) hn (good_flat he) (good_flat hf)
  · rwa [bound_flat,bound_flat,Int.natAbs_natCast]
  · rwa [code_flat,code_flat]
end Expr
end MF01.Whole7
