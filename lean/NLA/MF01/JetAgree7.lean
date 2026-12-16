import NLA.MF01.Shift7

/-! Two-variable identities modulo Z^23. A monomial U^e Z^j in row
n is stored as (e,k,j,0,0) with e+2k=n+j. For j<23 and n≤25 the
key k+26j is lossless. Terms of higher Z-degree have key ≥598. -/
namespace MF01.Whole7.Jet
open Terms19 (Mon Point)

def pt {R : Type*} [CommRing R] (z u : R) : Point R := ⟨u,1,z,1,1⟩

def valid (n : ℕ) (m : Mon) : Bool :=
  m.y+2*m.z == n+m.w && m.a == 0 && m.b == 0

def validList (n : ℕ) (f : Terms) := f.all fun t => valid n t.1

def liftKey (n j : ℕ) : Mon := ⟨n+j/26-2*(j%26),j%26,j/26,0,0⟩

lemma lift_key {m : Mon} {n : ℕ} (hn : n≤25) (h : valid n m=true) (hw : m.w < 23) :
    liftKey n (key m)=m ∧ key m<598 := by
  rcases m with ⟨e,k,j,a,b⟩
  simp only [valid,Bool.and_eq_true,beq_iff_eq,key,liftKey,Mon.mk.injEq] at *
  omega

lemma valid_times {n m : ℕ} {f g : Terms}
    (h : validList n f=true) (k : validList m g=true) :
    validList (n+m) (times f g)=true := by
  simp only [validList,List.all_eq_true,valid,Bool.and_eq_true,beq_iff_eq] at *
  intro u hu
  obtain ⟨x,hx,hu⟩ := List.mem_flatMap.mp hu
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hu
  have ha := h x hx
  have hb := k y hy
  simp only [pair,Mon.add]
  omega

def ok : {n : ℕ} → Expr n → Bool
  | _,.leaf n f => validList n f
  | _,.add f g => ok f && ok g
  | _,.mul f g => ok f && ok g

lemma valid_flat {n : ℕ} {e : Expr n} (h : ok e=true) : validList n e.flat=true := by
  induction e with
  | leaf => exact h
  | add p q ip iq =>
    simp only [ok,Bool.and_eq_true] at h
    simp only [Expr.flat,validList,List.all_append,Bool.and_eq_true]
    exact ⟨ip h.1,iq h.2⟩
  | mul p q ip iq =>
    simp only [ok,Bool.and_eq_true] at h
    exact valid_times (ip h.1) (iq h.2)

variable {R : Type*} [CommRing R] {z : R} (u : R) {n : ℕ}

lemma eval_jet (hz : z^23=0) (hn : n≤25) {f : Terms} (hf : validList n f=true) :
    eval (pt z u) f = ∑ i ∈ Finset.range 598, val (pt z u) (liftKey n i)*(digit i f:R) := by
  induction f with
  | nil => simp [eval,digit]
  | cons t ts ih =>
    simp only [validList,List.all_cons,Bool.and_eq_true] at hf
    simp only [eval,digit,ih hf.2,Int.cast_add,mul_add,Finset.sum_add_distrib]
    refine congrArg (· + ∑ i ∈ Finset.range 598, val (pt z u) (liftKey n i)*(digit i ts:R)) ?_
    by_cases hw : t.1.w < 23
    · obtain ⟨he,hk⟩ := lift_key hn hf.1 hw
      rw [Finset.sum_eq_single_of_mem (key t.1) (Finset.mem_range.mpr hk)]
      · simp [he]
      · intro i _ hi
        simp [Ne.symm hi]
    · have hp : z^t.1.w=0 := by
        rw [show t.1.w=23+(t.1.w-23) by omega,pow_add,hz,zero_mul]
      simp only [val,pt,hp,mul_zero,zero_mul]
      symm
      apply Finset.sum_eq_zero
      intro i hi
      have hne : key t.1 ≠ i := by
        have := Finset.mem_range.mp hi
        unfold key
        omega
      simp [hne]

def check (k : ℕ) (e f : Expr n) :=
  n≤25 && ok e && ok f && e.bound+f.bound < 2^k &&
    (e.shiftCode k-f.shiftCode k) % (2^(k*598)) == 0

theorem sound (hz : z^23=0) {k : ℕ} {e f : Expr n} (h : check k e f=true) :
    Expr.atPoint (pt z u) e=Expr.atPoint (pt z u) f := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at h
  obtain ⟨⟨⟨⟨hn,he⟩,hf⟩,hb⟩,hh⟩ := h
  rw [← Expr.at_flat,← Expr.at_flat,eval_jet u hz hn (valid_flat he),
    eval_jet u hz hn (valid_flat hf)]
  have hw : mass e.flat+mass f.flat < ((2:ℤ)^k).natAbs := by
    simpa only [Expr.bound_flat,Int.natAbs_pow,show (2:ℤ).natAbs=2 from rfl] using hb
  have hd : ((2:ℤ)^k)^598 ∣ pack (2^k) e.flat-pack (2^k) f.flat := by
    rw [Expr.code_eq,Expr.code_eq,pow_mul] at hh
    rw [Expr.code_flat,Expr.code_flat,Int.dvd_iff_emod_eq_zero]
    exact hh
  apply Finset.sum_congr rfl
  intro i hi
  rw [equal_digits hw hd i (Finset.mem_range.mp hi)]

end MF01.Whole7.Jet
