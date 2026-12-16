import NLA.MF01.ContactDifferential

/-! Endpoint multiplicities of the first normalized gap.
The only undetermined coefficient before the final order satisfies
i = 2s in the residue field. -/
open Polynomial
namespace MF01.LastGate.ContactLift
variable {F : Type*} [Field F] {U A : F[X]} {x : F} {d s i : ℕ}

lemma euler (x : F) (n : ℕ) (P : F[X]) :
    (X-C x)*derivative ((X-C x)^n*P)=
      (X-C x)^n*(C (n:F)*P+(X-C x)*derivative P) := by
  cases n with
  | zero => simp
  | succ n =>
    rw [derivative_mul,derivative_pow,Nat.add_sub_cancel,derivative_sub,derivative_X,
      derivative_C,sub_zero,pow_succ]
    ring

lemma lead_wr (x : F) (s i : ℕ) (U V : F[X]) :
    (X-C x)*wr ((X-C x)^s*U) ((X-C x)^i*V)=
      (X-C x)^(s+i)*(C (2*(s:F)-i)*U*V+(X-C x)*wr U V) := by
  rw [wr,wr,pow_add,map_sub,map_mul (C : F →+* F[X]),map_ofNat]
  linear_combination 2*((X-C x)^i*V)*euler x s U-((X-C x)^s*U)*euler x i V

lemma rise (hu : U.eval x≠0) (h : (X-C x)^d∣wr ((X-C x)^s*U) A)
    (hi : s+i≤d) (hne : 2*(s:F)≠(i:F)) (ha : (X-C x)^i∣A) :
    (X-C x)^(i+1)∣A := by
  obtain ⟨V,rfl⟩ := ha
  have hy := (monic_X_sub_C x).ne_zero
  have he := (pow_dvd_pow (X-C x) hi).trans h
  have hd := mul_dvd_mul_left (X-C x) he
  rw [lead_wr,mul_comm (X-C x) ((X-C x)^(s+i)),
    mul_dvd_mul_iff_left (pow_ne_zero _ hy),
    dvd_add_left (dvd_mul_right _ _),dvd_iff_isRoot,IsRoot,eval_mul,eval_mul,eval_C] at hd
  rw [pow_succ]
  exact mul_dvd_mul_left _ (dvd_iff_isRoot.mpr
    ((mul_eq_zero.mp hd).resolve_left (mul_ne_zero (sub_ne_zero.mpr hne) hu)))

lemma ascend {j : ℕ} (hu : U.eval x≠0) (h : (X-C x)^d∣wr ((X-C x)^s*U) A)
    (h0 : (X-C x)^i∣A) (hi : i ≤ j) (hj : s+j≤d+1)
    (hn : ∀ k : ℕ, i ≤ k → k<j → 2*(s:F)≠(k:F)) : (X-C x)^j∣A := by
  induction j,hi using Nat.le_induction with
  | base => exact h0
  | succ k hk ih =>
    exact rise hu h (by omega : s+k≤d) (hn k hk (by omega))
      (ih (by omega) (fun l hl hl' => hn l hl (by omega)))

lemma resonance {r : ℕ} (hu : U.eval x≠0)
    (h : (X-C x)^d∣wr ((X-C x)^s*U) A)
    (hr : s+r≤d) (he : 2*(s:F)=(r:F))
    (hn : ∀ k : ℕ, k≤d-s → k≠r → 2*(s:F)≠(k:F)) :
    ∃ c : F, (X-C x)^(d+1-s)∣A-C c*(X-C x)^r*U^2 := by
  have ha := ascend hu h (show (X-C x)^0∣A by simp) (Nat.zero_le r)
    (by omega) (fun k _ hk => hn k (by omega) (by omega))
  obtain ⟨V,hv⟩ := ha
  let c := V.eval x/(U.eval x)^2
  have hc : X-C x∣V-C c*U^2 := by
    rw [dvd_iff_isRoot,IsRoot,eval_sub,eval_mul,eval_pow,eval_C,sub_eq_zero]
    exact (div_mul_cancel₀ _ (pow_ne_zero 2 hu)).symm
  have hm : wr ((X-C x)^s*U) (C c*(X-C x)^r*U^2)=0 := by
    rw [mul_comm (C c),mul_assoc]
    apply mul_left_cancel₀ (monic_X_sub_C x).ne_zero
    rw [lead_wr,he,sub_self,map_zero,zero_mul,zero_mul,zero_add,
      wr,derivative_C_mul,sq,derivative_mul]
    ring
  have hh : (X-C x)^d∣wr ((X-C x)^s*U) (A-C c*(X-C x)^r*U^2) := by
    have hh' := dvd_sub h (show (X-C x)^d∣wr ((X-C x)^s*U) (C c*(X-C x)^r*U^2)
      by rw [hm];exact dvd_zero _)
    convert hh' using 1
    simp only [wr,derivative_sub]
    ring
  refine ⟨c,ascend hu hh (i:=r+1) ?_ (by omega) (by omega)
    (fun k _ hk => hn k (by omega) (by omega))⟩
  rw [hv,mul_comm (C c),mul_assoc _ (C c),← mul_sub,pow_succ]
  exact mul_dvd_mul_left _ hc

end MF01.LastGate.ContactLift
