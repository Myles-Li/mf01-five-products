import NLA.MF01.JetDifference19

/-! Exact signed radix checks with a cutoff. The norm bound below
    prevents carries between different monomials, even for negative
    integer coefficients. Local weights are 1,1,9 for z,a,b. -/

open Polynomial
namespace MF01.JetRadix

structure Mon where
  t : ℕ
  a : ℕ
  b : ℕ
  z : ℕ

abbrev Terms := List (Mon × ℤ)

def weight (u : Mon) := u.a+9*u.b+u.z
def key (u : Mon) := u.a+28*u.b+112*u.t
def decode (n j : ℕ) : Mon :=
  ⟨j/112,j%28,j/28%4,n-(j%28+9*(j/28%4))⟩

lemma decode_key {u : Mon} {n : ℕ} (hn : n≤27) (hu : weight u=n) :
    decode n (key u)=u := by
  rcases u with ⟨t,a,b,z⟩
  change a+9*b+z=n at hu
  have ha : a<28 := by omega
  have hb : b<4 := by omega
  have hc : a+28*b<112 := by omega
  simp only [key,decode,Mon.mk.injEq]
  rw [Nat.add_mul_div_left _ _ (by decide),Nat.div_eq_of_lt hc,zero_add,
    show a+28*b+112*t=a+28*(b+4*t) by omega,
    Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt ha,
    Nat.add_mul_div_left _ _ (by decide),Nat.div_eq_of_lt ha,zero_add,
    Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hb]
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

variable {R : Type*} [CommRing R] (z a b : R)

def val (u : Mon) := z^u.z*a^u.a*b^u.b

noncomputable def eval : Terms → R[X]
  | [] => 0
  | u::us => monomial u.1.t (val z a b u.1*(u.2:R))+eval us

lemma coeff_eval {n : ℕ} {f : Terms} (hn : n≤27) (hf : good n f=true) (i : ℕ) :
    (eval z a b f).coeff i =
      ∑ j ∈ Finset.range (112*(i+1)),
        (if (decode n j).t=i then val z a b (decode n j) else 0)*(digit j f:R) := by
  induction f with
  | nil => simp [eval,digit]
  | cons u us ih =>
    simp only [good,List.all_cons,Bool.and_eq_true,beq_iff_eq] at hf
    rw [eval,coeff_add,ih hf.2,coeff_monomial]
    simp only [digit,Int.cast_add,mul_add,Finset.sum_add_distrib]
    rw [← Nat.mul_add]
    congr 1
    by_cases h : key u.1 < 112*(i+1)
    · rw [Finset.sum_eq_single_of_mem (key u.1) (Finset.mem_range.mpr h)]
      · rw [decode_key hn hf.1,if_pos rfl]
        split <;> simp
      · intro j _ hj
        rw [if_neg (Ne.symm hj),Int.cast_zero,mul_zero]
    · have hne : u.1.t ≠ i := by
        have hu := hf.1
        dsimp only [weight,key] at hu h
        omega
      rw [if_neg hne]
      symm
      apply Finset.sum_eq_zero
      intro j hj
      rw [Finset.mem_range] at hj
      rw [if_neg (show key u.1≠j by omega),Int.cast_zero,mul_zero]

theorem trunc {n : ℕ} {f g : Terms} {B : ℤ} {l : ℕ}
    (hn : n≤27) (hf : good n f=true) (hg : good n g=true)
    (hb : mass f+mass g<B.natAbs) (h : B^(112*l) ∣ pack B f-pack B g) :
    ∀ i, i<l → (eval z a b f).coeff i=(eval z a b g).coeff i := by
  intro i hi
  rw [coeff_eval z a b hn hf,coeff_eval z a b hn hg]
  apply Finset.sum_congr rfl
  intro j hj
  rw [Finset.mem_range] at hj
  rw [equal_digits hb h j (by omega)]

end MF01.JetRadix
