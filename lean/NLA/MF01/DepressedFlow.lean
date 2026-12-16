import NLA.MF01.DepressedCentral

/-! Retain both the shifted output and the exact constant correction.
    The latter is needed for the identity in degree 32. -/
open Polynomial
namespace MF01.LastGate.Depressed
variable {F : Type*} [Field F] [CharP F 13] {a b : ℕ}

lemma rev_linear_power (c : F) :
    reflect 13 ((X+C c)^13)=1+C (c^13)*X^13 := by
  have : Fact (Nat.Prime 13) := ⟨by decide⟩
  rw [add_pow_char _ _ 13,← map_pow,reflect_add,rev_power,reflect_C]

variable (r : Core F a b)

lemma rev_output (hu : r.top.natDegree≤6) :
    reflect 32 (P r)=A r*U r+C r.θ*X^19 := by
  have hw (c : F) : ((X+C c)^13).natDegree≤13 := by
    rw [natDegree_pow,natDegree_X_add_C,mul_one]
  have h1 := hw (center r)
  have h2 := hw (center r-r.d)
  rw [translated r hu,reflect_add,reflect_C_mul_X_pow,revAt_le (by decide : 13≤32),
    reflect_mul _ _ (natDegree_mul_le_of_le h1 h2) (deg_M r hu),
    reflect_mul _ _ h1 h2,rev_linear_power,rev_linear_power]
  rfl

lemma flow (hu : r.top.natDegree≤6) :
    ContactFlow (U r) (W r) (A r) (C r.θ+G r*X) := by
  have p := rows r
  refine ⟨start_U r hu,?_,natDegree_reflect_le.trans (max_le le_rfl p.degS),
    pair_flat _ _,pair_start _ _,?_,?_⟩
  · rw [W,coeff_reflect,revAt_le (by decide : 0≤16)]
    exact p.topS
  · have he : reflect 32 ((taylor (center r) r.S)^2-P r)=G r*X^20 :=
      rev_pad 20 p.degG
    rw [reflect_sub,sq,reflect_mul _ _ p.degS p.degS,← sq,rev_output r hu] at he
    rw [W,sub_eq_iff_eq_add.mp he]
    ring
  rw [coeff_add,coeff_C,coeff_mul_X,next_G,next_U r hu,mul_zero,zero_mul]
  simp

lemma raw_square (hu : r.top.natDegree≤6) :
    W r^2=A r*U r+X^19*(C r.θ+rawG r*X)+C (shift r)*X^32 := by
  rw [(flow r hu).sqr,gap_change]
  ring

lemma raw_flow (hu : r.top.natDegree≤6) (hc : shift r=0) :
    ContactFlow (U r) (W r) (A r) (C r.θ+rawG r*X) := by
  simpa only [gap_change,hc,map_zero,zero_mul,add_zero] using flow r hu

end MF01.LastGate.Depressed
