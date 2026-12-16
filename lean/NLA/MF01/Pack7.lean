import NLA.MF01.Terms19
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Tactic.NormNum

/-!
A radix checker for homogeneous identities. All arithmetic is natural-number
arithmetic. Equality of packed evaluations is used only if both total masses
are smaller than the radix and the weights are checked. No probabilistic
substitution or external arithmetic oracle is needed.
-/

namespace MF01.Terms19.Pack7

abbrev Terms := List (Mon × ℕ)

-- Weights of the filler, the free parameter, c, d and a fourth input.
def wt (u : Mon) := u.y + u.z + 3*u.w + 4*u.a + 2*u.b

def key (u : Mon) := u.z + 43*(u.w + 15*(u.a + 11*u.b))

def decode (n j : ℕ) : Mon :=
  let y := j%43
  let r := j/43%15
  let s := j/43/15%11
  let b := j/43/15/11
  ⟨n-(y + 3*r + 4*s + 2*b),y,r,s,b⟩

lemma unique {u : Mon} {n : ℕ} (hn : n ≤ 42) (hu : wt u = n) :
    decode n (key u) = u ∧ key u < 160000 := by
  rcases u with ⟨x,y,r,s,b⟩
  simp only [decode,key,wt,Mon.mk.injEq] at *
  have hy : y < 43 := by omega
  have hr : r < 15 := by omega
  have hs : s < 11 := by omega
  have pa : (y + 43*(r+15*(s+11*b)))/43 = r+15*(s+11*b) := by
    rw [Nat.add_mul_div_left _ _ (by decide),Nat.div_eq_of_lt hy,zero_add]
  have pb : (r+15*(s+11*b))/15 = s+11*b := by
    rw [Nat.add_mul_div_left _ _ (by decide),Nat.div_eq_of_lt hr,zero_add]
  have pc : (s+11*b)/11 = b := by
    rw [Nat.add_mul_div_left _ _ (by decide),Nat.div_eq_of_lt hs,zero_add]
  rw [pa,pb,pc,Nat.add_mul_mod_self_left,Nat.add_mul_mod_self_left,Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt hy,Nat.mod_eq_of_lt hr,Nat.mod_eq_of_lt hs]
  omega

def radix : ℕ := 8388608

def pack (b : ℕ) : Terms → ℕ
  | [] => 0
  | t::ts => t.2 * b ^ (key t.1) + pack b ts

def digit (j : ℕ) : Terms → ℕ
  | [] => 0
  | t::ts => (if key t.1 = j then t.2 else 0) + digit j ts

def shift (j : ℕ) : Terms → ℕ
  | [] => 0
  | t::ts => (if j ≤ key t.1 then t.2 * radix^(key t.1-j) else 0) + shift j ts

lemma shift_zero (ts : Terms) : shift 0 ts = pack radix ts := by
  induction ts with
  | nil => rfl
  | cons t ts ih => simp [shift,pack,ih]

lemma digit_bound (j : ℕ) (ts : Terms) : digit j ts ≤ pack 1 ts := by
  induction ts with
  | nil => simp [digit,pack]
  | cons t ts ih =>
    simp only [digit,pack,one_pow,mul_one]
    split <;> omega

lemma shift_step (j : ℕ) (ts : Terms) :
    shift j ts = digit j ts + radix * shift (j+1) ts := by
  induction ts with
  | nil => simp [digit,shift]
  | cons t ts ih =>
    rw [shift,ih,digit,shift,mul_add]
    rcases lt_trichotomy (key t.1) j with h|h|h
    · rw [if_neg (by omega),if_neg (by omega),if_neg (by omega)]
      omega
    · simp [h,add_assoc]
    · rw [if_pos (by omega),if_neg (by omega),if_pos (by omega),
        show key t.1-j = key t.1-(j+1)+1 by omega,pow_succ]
      ring

lemma equal_digits {f g : Terms} (hf : pack 1 f < radix) (hg : pack 1 g < radix)
    (h : pack radix f = pack radix g) (i : ℕ) : digit i f = digit i g := by
  have h' : ∀ j, shift j f = shift j g := by
    intro j
    induction j with
    | zero => simpa only [shift_zero] using h
    | succ j ih =>
      rw [shift_step,shift_step j g] at ih
      have hf' := (digit_bound j f).trans_lt hf
      have hg' := (digit_bound j g).trans_lt hg
      unfold radix at ih hf' hg'
      omega
  have he := h' i
  rw [shift_step,shift_step i g,h' (i+1)] at he
  omega

variable {K : Type*} [Field K] (x : Point K)

def read : Terms → K
  | [] => 0
  | t::ts => mon x t.1 * (t.2:K) + read ts

def good (n : ℕ) (f : Terms) := f.all fun t => wt t.1 == n

lemma read_digit {f : Terms} {n : ℕ} (hn : n ≤ 42) (hf : good n f = true) :
    read x f = ∑ i ∈ Finset.range 160000, mon x (decode n i) * (digit i f : K) := by
  induction f with
  | nil => simp [read,digit]
  | cons t ts ih =>
    simp only [good,List.all_cons,Bool.and_eq_true,beq_iff_eq] at hf
    obtain ⟨he,hk⟩ := unique hn hf.1
    simp only [read,digit,ih hf.2,Nat.cast_add,mul_add,Finset.sum_add_distrib]
    refine congrArg (· + ∑ i ∈ Finset.range 160000, mon x (decode n i)*(digit i ts : K)) ?_
    rw [Finset.sum_eq_single_of_mem (key t.1) (Finset.mem_range.mpr hk)]
    · simp [he]
    · intro i _ hi
      simp [Ne.symm hi]

def termProd (t u : Mon × ℕ) : Mon × ℕ := (t.1.add u.1,t.2*u.2)

def times (f g : Terms) := f.flatMap fun t => g.map (termProd t)

lemma pack_append (b : ℕ) (f g : Terms) : pack b (f ++ g) = pack b f + pack b g := by
  induction f with
  | nil => simp [pack]
  | cons t ts ih => simp [pack,ih,add_assoc]

lemma pack_times (b : ℕ) (f g : Terms) : pack b (times f g) = pack b f * pack b g := by
  have h (t : Mon × ℕ) :
      pack b (g.map (termProd t)) = t.2 * b^(key t.1) * pack b g := by
    induction g with
    | nil => simp [pack]
    | cons u us ih =>
      rw [List.map_cons,pack,ih,pack]
      rw [show key (termProd t u).1 = key t.1 + key u.1 by
        simp only [key,termProd,Mon.add]; omega,pow_add]
      simp only [termProd]
      ring
  induction f with
  | nil => simp [times,pack]
  | cons t ts ih =>
    rw [show times (t::ts) g = g.map (termProd t) ++ times ts g by rfl,
        pack_append,h,ih,pack,add_mul]

lemma read_append (f g : Terms) : read x (f ++ g) = read x f + read x g := by
  induction f with
  | nil => simp [read]
  | cons t ts ih => simp [read,ih,add_assoc]

lemma read_times (f g : Terms) : read x (times f g) = read x f * read x g := by
  have h (t : Mon × ℕ) :
      read x (g.map (termProd t)) = mon x t.1 * (t.2:K) * read x g := by
    induction g with
    | nil => simp [read]
    | cons u us ih =>
      rw [List.map_cons,read,ih,read]
      simp only [termProd,mon,Mon.add,pow_add,Nat.cast_mul]
      ring
  induction f with
  | nil => simp [times,read]
  | cons t ts ih =>
    rw [show times (t::ts) g = g.map (termProd t) ++ times ts g by rfl,
        read_append,h,ih,read,add_mul]

lemma good_times {n m : ℕ} {f g : Terms} (hf : good n f = true) (hg : good m g = true) :
    good (n+m) (times f g) = true := by
  simp only [good,List.all_eq_true,beq_iff_eq] at *
  intro t ht
  obtain ⟨u,hu,h⟩ := List.mem_flatMap.mp ht
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp h
  specialize hf u hu
  specialize hg v hv
  simp only [wt,termProd,Mon.add] at *
  omega

inductive Expr : ℕ → Type
  | data (n : ℕ) (f : Terms) : Expr n
  | plus {n : ℕ} (f g : Expr n) : Expr n
  | prod {n m : ℕ} (f : Expr n) (g : Expr m) : Expr (n+m)

namespace Expr

def flat : {n : ℕ} → Expr n → Terms
  | _, data _ f => f
  | _, plus f g => flat f ++ flat g
  | _, prod f g => times (flat f) (flat g)

def check : {n : ℕ} → Expr n → Bool
  | _, data n f => good n f
  | _, plus f g => check f && check g
  | _, prod f g => check f && check g

def value (b : ℕ) : {n : ℕ} → Expr n → ℕ
  | _, data _ f => pack b f
  | _, plus f g => value b f + value b g
  | _, prod f g => value b f * value b g

def applyAt : {n : ℕ} → Expr n → K
  | _, data _ f => read x f
  | _, plus f g => applyAt f + applyAt g
  | _, prod f g => applyAt f * applyAt g

variable {n : ℕ}

theorem check_sound {e : Expr n} (h : e.check = true) : good n e.flat = true := by
  induction e with
  | data => exact h
  | plus f g ih jh =>
    simp only [check,Bool.and_eq_true] at h
    simp only [flat,good,List.all_append,Bool.and_eq_true]
    exact ⟨ih h.1,jh h.2⟩
  | prod f g ih jh =>
    simp only [check,Bool.and_eq_true] at h
    exact good_times (ih h.1) (jh h.2)

lemma value_eq (b : ℕ) (e : Expr n) : pack b e.flat = e.value b := by
  induction e with
  | data => rfl
  | plus f g ih jh => rw [flat,pack_append,ih,jh,value]
  | prod f g ih jh => rw [flat,pack_times,ih,jh,value]

lemma apply_eq (e : Expr n) : read x e.flat = applyAt x e := by
  induction e with
  | data => rfl
  | plus f g ih jh => rw [flat,read_append,ih,jh,applyAt]
  | prod f g ih jh => rw [flat,read_times,ih,jh,applyAt]

def matchTest (e f : Expr n) : Bool :=
  n ≤ 42 && e.check && f.check && e.value 1 < radix && f.value 1 < radix &&
    e.value radix == f.value radix

theorem sound {e f : Expr n} (h : matchTest e f = true) :
    applyAt x e = applyAt x f := by
  simp only [matchTest,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨hn,he⟩,hf⟩,he'⟩,hf'⟩,hv⟩ := h
  rw [← apply_eq,← apply_eq,read_digit x hn (check_sound he),read_digit x hn (check_sound hf)]
  rw [← value_eq] at he' hf'
  rw [← value_eq,← value_eq] at hv
  simp only [equal_digits he' hf' hv]

end Expr
end MF01.Terms19.Pack7
