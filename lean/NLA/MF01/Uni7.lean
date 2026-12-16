import NLA.MF01.PureRecenter7

/-! Reuse the signed digit bound for univariate substitution. In this
evaluation every key means the corresponding power of r. -/
namespace MF01.Whole7.Uni
open Terms19 (Mon Point)
variable {R : Type*} [CommRing R]

def pt (r : R) : Point R := ⟨1,r,r^26,r^(26*13),r^(26*13*9)⟩

lemma val_key (r : R) (m : Mon) : val (pt r) m = r^(key m) := by
  simp only [val,pt,one_pow,one_mul,← pow_mul,← pow_add,key]
  congr 1
  ring

lemma trunc {r : R} {n : ℕ} (h : r^n=0) (f : Terms) :
    eval (pt r) f = ∑ i ∈ Finset.range n, r^i*(digit i f:R) := by
  induction f with
  | nil => simp [eval,digit]
  | cons t ts ih =>
    simp only [eval,digit,ih,Int.cast_add,mul_add,Finset.sum_add_distrib,val_key]
    refine congrArg (· + ∑ i ∈ Finset.range n, r^i*(digit i ts:R)) ?_
    by_cases hi : key t.1<n
    · rw [Finset.sum_eq_single_of_mem (key t.1) (Finset.mem_range.mpr hi)]
      · simp
      · intro i _ he
        simp [Ne.symm he]
    · have hp : r^(key t.1)=0 := by
        rw [show key t.1=n+(key t.1-n) by omega,pow_add,h,zero_mul]
      rw [hp,zero_mul]
      symm
      apply Finset.sum_eq_zero
      intro i hm
      have := Finset.mem_range.mp hm
      simp [show key t.1≠i by omega]

def test (k n : ℕ) (e : Expr 0) (f : Terms) :=
  e.bound+mass f<2^k && (e.shiftCode k-quick k f) % (2^(k*n)) == 0

theorem test_sound {r : R} {k n : ℕ} {e : Expr 0} {f : Terms}
    (hr : r^n=0) (h : test k n e f=true) :
    Expr.atPoint (pt r) e=eval (pt r) f := by
  simp only [test,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at h
  obtain ⟨hb,he⟩ := h
  rw [← Expr.at_flat,trunc hr,trunc hr]
  have hw : mass e.flat+mass f < ((2:ℤ)^k).natAbs := by
    simpa only [Expr.bound_flat,Int.natAbs_pow,show (2:ℤ).natAbs=2 from rfl] using hb
  have hd : ((2:ℤ)^k)^n ∣ pack (2^k) e.flat-pack (2^k) f := by
    rw [Expr.code_eq,quick_eq,pow_mul] at he
    rw [Expr.code_flat,Int.dvd_iff_emod_eq_zero]
    exact he
  apply Finset.sum_congr rfl
  intro i hi
  rw [equal_digits hw hd i (Finset.mem_range.mp hi)]

def mod7 : Terms → Terms
  | [] => []
  | t::ts =>
    if t.2%7=0 then mod7 ts else (t.1,t.2%7)::mod7 ts

lemma eval_mod7 (h : (7:R)=0) (x : Point R) (f : Terms) :
    eval x f=eval x (mod7 f) := by
  induction f with
  | nil => rfl
  | cons t ts ih =>
    have he : (t.2:R) = ((t.2%7:ℤ):R) := by
      have hh := congrArg (Int.castRingHom R) (Int.emod_add_mul_ediv t.2 7)
      simpa only [Int.coe_castRingHom,Int.cast_add,Int.cast_mul,Int.cast_ofNat,h,zero_mul,add_zero]
        using hh.symm
    rw [eval,ih,he,mod7]
    split
    · rename_i ht
      rw [ht,Int.cast_zero,mul_zero,zero_add]
    · rfl

end MF01.Whole7.Uni
