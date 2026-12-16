import NLA.MF01.JetTriRows19

/-! Compact injective key for local weights at most 19. The three
    possible beta exponents use [0,19], [20,30], [40,41].
    Digit equality implies the original wide-radix test. -/
namespace MF01.JetRadix.Compact

def slot (u : Mon) := u.a+20*u.b+42*u.t
def unpack (n j : ℕ) : Mon :=
  ⟨j/42, j%42%20, j%42/20, n-(j%42%20+9*(j%42/20))⟩

lemma unpack_slot {u : Mon} {n : ℕ} (hn : n≤19) (hu : weight u=n) :
    unpack n (slot u)=u := by
  rcases u with ⟨t,a,b,z⟩
  change a+9*b+z=n at hu
  have ha : a<20 := by omega
  have hb : a+20*b<42 := by omega
  simp only [unpack,slot,Mon.mk.injEq]
  rw [Nat.add_mul_div_left _ _ (by decide),Nat.div_eq_of_lt hb,zero_add,
    Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hb,Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt ha,Nat.add_mul_div_left _ _ (by decide),Nat.div_eq_of_lt ha,zero_add]
  omega

def pack (B : ℤ) : Terms → ℤ
  | [] => 0
  | t::ts => t.2*B^(slot t.1)+pack B ts

def digit (j : ℕ) : Terms → ℤ
  | [] => 0
  | t::ts => (if slot t.1=j then t.2 else 0)+digit j ts

def shift (B : ℤ) (j : ℕ) : Terms → ℤ
  | [] => 0
  | t::ts => (if j ≤ slot t.1 then t.2*B^(slot t.1-j) else 0)+shift B j ts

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
    rcases lt_trichotomy (slot t.1) j with h|h|h
    · rw [if_neg (by omega),if_neg (by omega),if_neg (by omega)]
      ring
    · simp [h,add_assoc]
    · rw [if_pos (by omega),if_neg (by omega),if_pos (by omega),
        show slot t.1-j=slot t.1-(j+1)+1 by omega,pow_succ]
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


lemma wide {n l : ℕ} {B : ℤ} {f : Terms} (hn : n≤19) (hf : good n f=true) :
    B^(112*l) ∣ JetRadix.pack B f-
      ∑ j ∈ Finset.range (42*l),digit j f*B^(key (unpack n j)) := by
  induction f with
  | nil => simp [JetRadix.pack,digit]
  | cons u us ih =>
    simp only [good,List.all_cons,Bool.and_eq_true,beq_iff_eq] at hf
    simp only [JetRadix.pack,digit,add_mul,Finset.sum_add_distrib]
    rw [add_sub_add_comm]
    refine dvd_add ?_ (ih hf.2)
    by_cases h : slot u.1 < 42*l
    · rw [Finset.sum_eq_single_of_mem (slot u.1) (Finset.mem_range.mpr h)]
      · rw [unpack_slot hn hf.1,if_pos rfl,sub_self]
        exact dvd_zero _
      intro j _ hj
      rw [if_neg (Ne.symm hj),zero_mul]
    rw [Finset.sum_eq_zero (fun j hj => ?_),sub_zero]
    · have he := hf.1
      unfold weight at he
      unfold slot at h
      have h2 : u.1.b ≤ 2 := by omega
      have h3 : u.1.a+20*u.1.b<42 := by omega
      have h4 : l≤u.1.t := by omega
      apply dvd_mul_of_dvd_right
      apply pow_dvd_pow
      unfold key
      omega
    rw [Finset.mem_range] at hj
    rw [if_neg (show slot u.1≠j by omega),zero_mul]

lemma restore {n l : ℕ} {B : ℤ} {f g : Terms} (hn : n≤19)
    (hf : good n f=true) (hg : good n g=true)
    (hb : mass f+mass g<B.natAbs) (h : B^(42*l) ∣ pack B f-pack B g) :
    B^(112*l) ∣ JetRadix.pack B f-JetRadix.pack B g := by
  have h1 := wide (B:=B) (l:=l) hn hf
  have h2 := wide (B:=B) (l:=l) hn hg
  have he : ∀ j ∈ Finset.range (42*l),
      digit j f*B^(key (unpack n j))=digit j g*B^(key (unpack n j)) := by
    intro j hj
    rw [equal_digits hb h j (Finset.mem_range.mp hj)]
  rw [Finset.sum_congr rfl he] at h1
  simpa only [sub_sub_sub_cancel_right] using dvd_sub h1 h2

end MF01.JetRadix.Compact
