import NLA.MF01.CollisionOnly19

/-! Two scales for the pure quartic branch. All divisibility and residue
    relations take place in the original ring, without a value group. -/

open Polynomial
namespace MF01.Hermite19.Pure
variable {R F : Type*} [CommRing R] [IsDomain R] [Field F]

structure Scale (R F : Type*) [CommRing R] [IsDomain R] [Field F] where
  π : R →+* F
  t : R
  β : R
  nt : t ≠ 0
  rt : π t = 0
  ub : IsUnit β
  u2 : IsUnit (2:R)

namespace Scale
variable (s : Scale R F)
def factor (i : ℕ) : R := if i < 13 then s.t^i else s.t^(i-13)*s.β
def L (i : ℕ) (u : R) (c : F) : Prop := ∃ x, u = s.factor i*x ∧ s.π x = c

lemma factor_ne (i : ℕ) : s.factor i ≠ 0 := by
  unfold factor
  split
  · exact pow_ne_zero _ s.nt
  · exact mul_ne_zero (pow_ne_zero _ s.nt) s.ub.ne_zero

lemma zero (i : ℕ) : s.L i 0 0 := ⟨0,by rw [mul_zero],map_zero _⟩
lemma const (u : R) : s.L 0 u (s.π u) := ⟨u,by simp [factor],rfl⟩
lemma one : s.L 0 1 1 := by simpa using s.const 1

variable {s} {i j : ℕ} {u v : R} {a b : F}
lemma L.unique (h : s.L i u a) (g : s.L i u b) : a = b := by
  obtain ⟨x,hx,rfl⟩ := h
  obtain ⟨y,hy,rfl⟩ := g
  rw [mul_left_cancel₀ (s.factor_ne i) (hx.symm.trans hy)]

lemma L.add (h : s.L i u a) (g : s.L i v b) : s.L i (u+v) (a+b) := by
  obtain ⟨x,rfl,rfl⟩ := h
  obtain ⟨y,rfl,rfl⟩ := g
  exact ⟨x+y,(mul_add _ _ _).symm,map_add _ _ _⟩

lemma L.sub (h : s.L i u a) (g : s.L i v b) : s.L i (u-v) (a-b) := by
  obtain ⟨x,rfl,rfl⟩ := h
  obtain ⟨y,rfl,rfl⟩ := g
  exact ⟨x-y,(mul_sub _ _ _).symm,map_sub _ _ _⟩

lemma L.smul (h : s.L i u a) (r : R) : s.L i (r*u) (s.π r*a) := by
  obtain ⟨x,rfl,rfl⟩ := h
  exact ⟨r*x,by ring,map_mul _ _ _⟩

lemma L.half (h : s.L i (2*u) (2*a)) : s.L i u a := by
  obtain ⟨w,hw⟩ := s.u2.exists_right_inv
  have h2 := h.smul w
  rw [← mul_assoc,mul_comm w,hw,one_mul,← mul_assoc,mul_comm (s.π w),
    ← map_ofNat s.π 2,← map_mul,hw,map_one,one_mul] at h2
  exact h2

lemma L.sum {ι : Type*} {I : Finset ι} {f : ι → R} {g : ι → F}
    (h : ∀ j ∈ I, s.L i (f j) (g j)) : s.L i (∑ j ∈ I, f j) (∑ j ∈ I, g j) := by
  classical
  induction I using Finset.induction_on with
  | empty => simpa using s.zero i
  | @insert j I hj ih =>
    rw [Finset.sum_insert hj,Finset.sum_insert hj]
    exact (h j (by simp)).add (ih (fun k hk => h k (by simp [hk])))

def twist (i j : ℕ) (a b : F) : F :=
  if i < 13 ∧ j < 13 ∧ 13 ≤ i+j then 0 else a*b

lemma L.product (h : s.L i u a) (g : s.L j v b) (n : ℕ) (e : i+j=n)
    (hn : n≤25) : s.L n (u*v) (twist i j a b) := by
  obtain ⟨x,rfl,rfl⟩ := h
  obtain ⟨y,rfl,rfl⟩ := g
  by_cases hi : i < 13
  · by_cases hj : j < 13
    · by_cases hn' : n < 13
      · refine ⟨x*y,?_,by rw [map_mul,twist,if_neg (by omega)]⟩
        simp only [factor,if_pos hi,if_pos hj,if_pos (show i+j < 13 by omega),← e,pow_add]
        ring
      obtain ⟨w,hw⟩ := s.ub.exists_right_inv
      refine ⟨s.t^13*w*(x*y),?_,by simp [s.rt,twist,show 13 ≤ i+j by omega,hi,hj]⟩
      simp only [factor,if_pos hi,if_pos hj,if_neg hn']
      calc
        _ = s.t^(i+j)*(x*y) := by rw [pow_add]; ring
        _ = s.t^((n-13)+13)*(s.β*w)*(x*y) := by rw [e,Nat.sub_add_cancel (by omega),hw,mul_one]
        _ = _ := by rw [pow_add]; ring
    refine ⟨x*y,?_,by rw [map_mul,twist,if_neg (by omega)]⟩
    simp only [factor,if_pos hi,if_neg hj,if_neg (show ¬n<13 by omega),
      show n-13=i+(j-13) by omega,pow_add]
    ring
  have hj : j < 13 := by omega
  refine ⟨x*y,?_,by rw [map_mul,twist,if_neg (by omega)]⟩
  simp only [factor,if_neg hi,if_pos hj,if_neg (show ¬n<13 by omega),
    show n-13=i-13+j by omega,pow_add]
  ring

lemma L.mul (h : s.L i u a) (g : s.L j v b) (n : ℕ) (e : i+j=n)
    (hn : n≤25) (h' : i≥13 ∨ j≥13 ∨ n<13) : s.L n (u*v) (a*b) := by
  simpa only [twist,if_neg (show ¬(i < 13 ∧ j < 13 ∧ 13 ≤ i+j) by omega)]
    using h.product g n e hn

noncomputable def conv (f : ℕ → F) (n : ℕ) : F :=
  ∑ x ∈ Finset.antidiagonal n, twist x.1 x.2 (f x.1) (f x.2)

lemma square {f : ℕ → F} {p : R[X]} {n : ℕ} (hn : n≤25)
    (h : ∀ i, i≤n → s.L i (p.coeff i) (f i)) :
    s.L n ((p^2).coeff n) (conv f n) := by
  rw [sq,coeff_mul,conv]
  apply L.sum
  rintro ⟨i,j⟩ hij
  have e : i+j=n := Finset.mem_antidiagonal.mp hij
  exact (h i (by omega)).product (h j (by omega)) n e hn

lemma root {f : ℕ → F} {p : R[X]} {m : ℕ} (hm : m≤25)
    (h0 : p.coeff 0=1) (hf : f 0=1)
    (h : ∀ i, i≤m → s.L i ((p^2).coeff i) (conv f i)) :
    ∀ i, i≤m → s.L i (p.coeff i) (f i) := by
  intro i
  induction i using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    by_cases hn0 : n=0
    · rw [hn0,h0,hf]
      exact s.one
    let J := Finset.antidiagonal n
    let A (x : ℕ × ℕ) := p.coeff x.1 * p.coeff x.2
    let B (x : ℕ × ℕ) := twist x.1 x.2 (f x.1) (f x.2)
    have h1 : (n,0) ∈ J := Finset.mem_antidiagonal.mpr rfl
    have h2 : (0,n) ∈ J.erase (n,0) := by simp [J,hn0,Finset.mem_antidiagonal]
    let I := (J.erase (n,0)).erase (0,n)
    have hh : s.L n (∑ x ∈ I, A x) (∑ x ∈ I, B x) := by
      apply L.sum
      rintro ⟨i,j⟩ hij
      obtain ⟨ha,hij⟩ := Finset.mem_erase.mp hij
      obtain ⟨hb,hij⟩ := Finset.mem_erase.mp hij
      have hs : i+j=n := Finset.mem_antidiagonal.mp hij
      have he : ¬(i=0 ∧ j=n) := fun h => ha (Prod.ext h.1 h.2)
      have he' : ¬(i=n ∧ j=0) := fun h => hb (Prod.ext h.1 h.2)
      exact (ih i (by omega) (by omega)).product (ih j (by omega) (by omega)) n hs (by omega)
    have H := h n hn
    rw [sq,coeff_mul] at H
    change s.L n (∑ x ∈ J, A x) (∑ x ∈ J, B x) at H
    rw [← Finset.sum_erase_add _ _ h1,← Finset.sum_erase_add _ _ h2,
      ← Finset.sum_erase_add _ B h1,← Finset.sum_erase_add _ B h2] at H
    apply L.half
    simpa [A,B,I,h0,hf,twist,show ¬(n < 13 ∧ 13 ≤ n) by omega,add_assoc,two_mul] using H.sub hh
end Scale
end MF01.Hermite19.Pure
