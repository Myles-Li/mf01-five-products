import NLA.MF01.JetData7

/-! Reconstruct the two entries of the truncated square and every
mixed power used by the substitution. -/
namespace MF01.Whole7.Jet

def step (a b : ℕ) : Bool :=
  match a,b with
  | 0,0 => check 1300 (.leaf 0 [(⟨0,0,0,0,0⟩,1)]) (.leaf 0 (powers 0 0))
  | 0,j+1 => check 1300
    (.mul (.leaf (4*j) (powers 0 j)) (.leaf 4 (powers 0 1)))
    (.leaf (4*j+4) (powers 0 (j+1)))
  | i+1,j => check 1300
    (.mul (.leaf (3*i+4*j) (powers i j)) (.leaf 3 (powers 1 0)))
    (.leaf (3*i+4*j+3) (powers (i+1) j))

def allPowers := (List.range 9).all fun i =>
  (List.range 7).all fun j => if 3*i+4*j≤25 then step i j else true

set_option maxRecDepth 16000
set_option maxHeartbeats 1800000
set_option exponentiation.threshold 1200000

lemma pow_checks : allPowers=true := by decide +kernel

lemma pow_step {a b : ℕ} (h : 3*a+4*b≤25) : step a b=true := by
  have he := pow_checks
  simp only [allPowers,List.all_eq_true,List.mem_range] at he
  simpa only [if_pos h] using he a (by omega) b (by omega)

variable {R : Type*} [CommRing R] (u : R) {z : R}
noncomputable def third (z u : R) := eval (pt z u) (powers 1 0)
noncomputable def fourth (z u : R) := eval (pt z u) (powers 0 1)

lemma pow_correct (hz : z^23=0) : Correct z u powers (third z u) (fourth z u) := by
  intro i j h
  induction i with
  | zero =>
    induction j with
    | zero =>
      have he := sound u hz (show step 0 0=true from pow_step h)
      simpa [Expr.atPoint,eval,val,pt] using he.symm
    | succ j ih =>
      have he := sound u hz (show step 0 (j+1)=true from pow_step h)
      simp only [Expr.atPoint] at he
      rw [← he,ih (by omega),pow_succ,mul_assoc]
      rfl
  | succ i ih =>
    have he := sound u hz (show step (i+1) j=true from pow_step h)
    simp only [Expr.atPoint] at he
    rw [← he,ih (by omega),pow_succ,mul_right_comm]
    rfl

end MF01.Whole7.Jet
