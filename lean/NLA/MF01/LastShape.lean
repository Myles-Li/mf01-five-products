import NLA.MF01.LastTests

/-! At separated endpoints the input to the tests has at most seven
free coefficients. At a collision it has degree at most seven. -/
open Polynomial
namespace MF01.LastGate
variable {F : Type*} [Field F] {a b : ℕ}

lemma deg_right (n : ℕ) : ((X-1:F[X])^n).natDegree=n := by
  rw [natDegree_pow,show (X-1:F[X]).natDegree=1 from natDegree_X_sub_C 1,mul_one]

lemma rev_right (n : ℕ) : reflect n ((X-1:F[X])^n)=(1-X)^n := by
  induction n with
  | zero => simp [reflect_one]
  | succ n ih =>
    rw [pow_succ,reflect_mul _ _ (deg_right n).le
      (show (X-1:F[X]).natDegree≤1 from (natDegree_X_sub_C 1).le),ih,
      reflect_sub,reflect_one,show reflect 1 (X:F[X])=1 by simp,pow_one,pow_succ]

lemma rev_drop {D : F[X]} (hd : D.natDegree=9) {k : ℕ} (h : X^k∣D) :
    (reflect 9 D).natDegree≤9-k := by
  obtain ⟨Q,hq⟩ := h
  have hn : D≠0 := ne_zero_of_natDegree_gt (show 0<D.natDegree by omega)
  have hq' : Q≠0 := by intro he;rw [he,mul_zero] at hq;exact hn hq
  rw [hq,natDegree_mul (pow_ne_zero _ X_ne_zero) hq',natDegree_X_pow] at hd
  have ht := reflect_mul _ _ (natDegree_X_pow (R:=F) k).le (le_refl Q.natDegree)
  rw [hd,rev_power,one_mul] at ht
  rw [hq,ht]
  exact natDegree_reflect_le.trans (max_le (by omega) (by omega))

lemma Core.separate_shape (r : Core F a b) (hp : Covered a b) (hd : r.d=1) :
    ∃ M : F[X], M.coeff 0=1 ∧ M.natDegree≤32-a-b ∧
      r.top=(1-X)^(b-13)*M-C r.θ*X^6 := by
  obtain ⟨-,hl,hr⟩ := r.cases.resolve_right (by rintro ⟨hz,-⟩;exact one_ne_zero (hd.symm.trans hz))
  unfold Covered Pair26 at hp
  have hl' : X^(a-10)∣r.D+C r.θ*X^3 :=
    dvd_add hl (dvd_mul_of_dvd_right (pow_dvd_pow _ (by omega)) _)
  obtain ⟨Q,hq⟩ := coprime01.pow.mul_dvd hl' hr
  have ht : (C r.θ*X^3).natDegree<r.D.natDegree := (natDegree_C_mul_le _ _).trans_lt
    (by rw [natDegree_X_pow,r.degree];decide)
  have hm := r.monic.add_of_left (degree_lt_degree ht)
  have hn := (natDegree_add_eq_left_of_natDegree_lt ht).trans r.degree
  have hR : ((X-1:F[X])^(b-13)).Monic := by simpa using (monic_X_sub_C (1:F)).pow (b-13)
  have hA := (monic_X.pow (a-10)).mul hR
  rw [hq] at hm hn
  have hmQ := hA.of_mul_monic_left hm
  rw [hA.natDegree_mul hmQ,(monic_X.pow (a-10)).natDegree_mul hR,
    natDegree_X_pow,deg_right] at hn
  refine ⟨reflect Q.natDegree Q,?_,natDegree_reflect_le.trans (max_le (by omega) (by omega)),?_⟩
  · rw [coeff_reflect,revAt_le (Nat.zero_le _),Nat.sub_zero,hmQ.coeff_natDegree]
  have he := congrArg (reflect 9) hq
  have hx := (natDegree_X_pow (R:=F) (a-10)).le
  have hy := (deg_right (F:=F) (b-13)).le
  have hrQ := reflect_mul _ _ (natDegree_mul_le_of_le hx hy) (le_refl Q.natDegree)
  rw [hn,reflect_mul _ _ hx hy,rev_power,one_mul,rev_right] at hrQ
  rw [reflect_add,reflect_C_mul_X_pow,revAt_le (by decide : 3≤9),hrQ] at he
  exact eq_sub_of_add_eq he

variable [CharP F 13]

lemma Core.collision_shape (r : Core F a b) (hd : r.d=0) :
    r.top≠1 ∧ r.top.natDegree≤7 ∧
    (a+b=27 → r.top.natDegree≤6) ∧ (a≠13 → r.θ=0) := by
  obtain ⟨-,h2,h3,hθ,hn⟩ := r.cases.resolve_left (by rintro ⟨hz,-⟩;exact zero_ne_one (hd.symm.trans hz))
  refine ⟨?_,rev_drop r.degree h2,fun he => rev_drop r.degree (h3 he),hθ⟩
  intro he
  have hD : r.D=X^9 := by
    have hh := congrArg (reflect 9) he
    rwa [top,reflect_reflect,reflect_one] at hh
  have ht := r.root_tests.2.2.2
  simp [he,coeff_one] at ht
  exact (hn.resolve_left (not_not.mpr hD)) ht

end MF01.LastGate
