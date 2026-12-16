import NLA.MF01.DepressedDivision

/-! One centered specialization for every Core with degree at most six.
    No endpoint separation or nonvanishing assumption is imposed. -/
open Polynomial
namespace MF01.LastGate
namespace Depressed
variable {F : Type*} [Field F] [CharP F 13] {a b : ℕ} (r : Core F a b)

theorem data (hu : r.top.natDegree≤6) : Data (U r) (W r) (A r) (G r) r.θ (lam r) := by
  have h : ContactFlow (U r) (W r) (pair (center r) r.d) (C r.θ+G r*X) := flow r hu
  have hn := next_U r hu
  obtain ⟨h17,h18,h19⟩ := tail_tests h hn
  obtain ⟨h9,h5⟩ := read_rows (rows r) h
  exact ⟨h.u,hn,deg_U r hu,⟨center r,r.d,rfl,rfl⟩,h,h9,h17,h18,h19,h5,small h,
    _,_,_,_,_,rows r,rev_output r hu,rfl,rfl⟩

theorem raw_data (hu : r.top.natDegree≤6) (hc : shift r=0) :
    Data (U r) (W r) (A r) (rawG r) r.θ (lam r) := by
  simpa only [gap_change,hc,map_zero,zero_mul,add_zero] using data r hu

lemma raw_quotient (hu : r.top.natDegree≤6) : (rawG r*U r^3).coeff 5=0 := by
  have he : X^12∣G r*U r^3-rawG r*U r^3 := by
    refine ⟨C (shift r)*U r^3,?_⟩
    rw [gap_change]
    ring
  exact (coeff_dvd_sub he (by decide : 5<12)).symm.trans (data r hu).quotient

omit [CharP F 13] in
lemma raw_gap_const : (rawG r).coeff 0=r.gap.coeff 0 :=
  (gap_same r (by decide : 0<12)).symm.trans (gap_const r)

lemma raw_flow_iff (hu : r.top.natDegree≤6) :
    ContactFlow (U r) (W r) (A r) (C r.θ+rawG r*X) ↔ shift r=0 := by
  refine ⟨fun h => ?_,raw_flow r hu⟩
  have he := raw_square r hu
  rw [h.sqr] at he
  have hz : C (shift r)*X^32=0 := add_left_cancel (he.symm.trans (add_zero _).symm)
  have hc := congrArg (fun t : F[X] => t.coeff 32) hz
  simpa [coeff_C_mul_X_pow] using hc

end Depressed
open Depressed
variable {F : Type*} [Field F] [CharP F 13] {a b : ℕ}

/-- The corrected gap and the literal translation have the same leading
    coefficient. In particular any test on that scalar transfers directly. -/
theorem Core.depressed (r : Core F a b) (hu : r.top.natDegree≤6) :
    Data (U r) (W r) (A r) (G r) r.θ (lam r) ∧
    (G r).coeff 0=r.gap.coeff 0 ∧
    G r=rawG r+C (r.θ*(center r)^13)*X^12 ∧
    FullRows (rawP r) (taylor (center r) r.S) (taylor (center r) r.B) (Depressed.L r) (rawE r) :=
  ⟨data r hu,gap_const r,gap_change r,raw_rows r⟩

end MF01.LastGate
