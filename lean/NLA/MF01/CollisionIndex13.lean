import NLA.MF01.DigitWeight13

/-! Certify that a linear index is injective on all monomials of
weight 119. Branch on exponent differences only. -/
namespace MF01.Seven.Big

abbrev Test := ℕ → ℕ → ℕ → ℕ → Bool → Bool

def bottom (p q x y : ℕ) (ok : Bool) : Bool :=
  if 3*y≤3*x+p ∧ 3*x≤3*y+q ∧ (p+x)%2=(q+y)%2 then
    ok && decide (x=y)
  else true

def step (w z : ℕ) (next : Test) (p q x y : ℕ) (ok : Bool) : Bool :=
  if w*y≤w*x+z*p ∧ w*x≤w*y+z*q then
    ((List.range (p/w+1)).all fun i =>
      next (p-w*i) q (x+z*i) y (ok && decide (i=0))) &&
    ((List.range (q/w+1)).all fun i =>
      next p (q-w*i) x (y+z*i) (ok && decide (i=0)))
  else true

theorem bottom_sound {p q x y b c B C s : ℕ} {ok : Bool}
    (h : bottom p q x y ok=true) (hp : p=2*b+3*c+s)
    (hq : q=2*B+3*C+s) (he : x+c=y+C) :
    ok=true ∧ c=C := by
  rw [bottom,if_pos (by omega),Bool.and_eq_true,decide_eq_true_eq] at h
  exact ⟨h.1,by omega⟩

theorem descend {test : Test} {w z p q x y m n l r a b s : ℕ} {ok : Bool}
    (hw : 0<w) (h : step w z test p q x y ok=true)
    (hp : p=l+w*m+s) (hq : q=r+w*n+s) (he : x+a+z*m=y+b+z*n)
    (hx : w*a≤z*l) (hy : w*b≤z*r) :
    ∃ p' q' x' y' s' ok', test p' q' x' y' ok'=true ∧ p'=l+s' ∧ q'=r+s' ∧
      x'+a=y'+b ∧ (ok'=true → ok=true ∧ m=n) := by
  have hl : w*y≤w*x+z*p := by
    rw [hp]
    nlinarith only [Nat.zero_le (w*b),Nat.zero_le (w*(z*n)),Nat.zero_le (z*s),
      congrArg (w*·) he,hx]
  have hr : w*x≤w*y+z*q := by
    rw [hq]
    nlinarith only [Nat.zero_le (w*a),Nat.zero_le (w*(z*m)),Nat.zero_le (z*s),
      congrArg (w*·) he,hy]
  rw [step,if_pos ⟨hl,hr⟩,Bool.and_eq_true,List.all_eq_true,List.all_eq_true] at h
  rcases le_total n m with hm | hm
  · obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le hm
    rw [Nat.mul_add] at hp he
    have hi : i∈List.range (p/w+1) := List.mem_range.mpr
      (Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le hw).mpr (by rw [mul_comm];omega)))
    refine ⟨_,_,_,_,w*n+s,_,h.1 i hi,by omega,by omega,by omega,?_⟩
    simp only [Bool.and_eq_true,decide_eq_true_eq]
    rintro ⟨h1,h2⟩
    exact ⟨h1,by omega⟩
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [Nat.mul_add] at hq he
  have hi : i∈List.range (q/w+1) := List.mem_range.mpr
    (Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le hw).mpr (by rw [mul_comm];omega)))
  refine ⟨_,_,_,_,w*m+s,_,h.2 i hi,by omega,by omega,by omega,?_⟩
  simp only [Bool.and_eq_true,decide_eq_true_eq]
  rintro ⟨h1,h2⟩
  exact ⟨h1,by omega⟩

def check119 : Test :=
  step 7 63897 (step 6 47323 (step 5 778 (step 4 39 bottom)))

set_option maxRecDepth 4096 in
theorem tested119 : check119 119 119 0 0 true=true := by decide +kernel

end MF01.Seven.Big
