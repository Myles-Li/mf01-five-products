import NLA.MF01.SquareApprox
import NLA.MF01.OrdinaryLift

/-! Simultaneous normalization of a polynomial and two scalars.
The common divisor is one of their coefficients, so reduction is nontrivial. -/
open Polynomial
namespace MF01.SquareError

variable {R F : Type*} [CommRing R] [IsDomain R] [PreValuationRing R] [Field F]

theorem normalize (π : R →+* F) {g t : R} {A : R[X]}
    (hg : g ≠ 0) (hgπ : π g = 0) (htπ : π t = 0) (ha : A.map π = 0) :
    ∃ (d u v : R) (W : R[X]), d ≠ 0 ∧ π d = 0 ∧
      g = d*u ∧ t = d*v ∧ A = C d*W ∧
      (π u = 0 → π v = 0 → W.map π = 0 → False) := by
  let xs := g :: t :: (List.range (A.natDegree+1)).map A.coeff
  obtain ⟨d,hd,hdvd⟩ := Truncated19.choose_common xs (by simp [xs])
  obtain ⟨u,hu⟩ := hdvd g (by simp [xs])
  obtain ⟨v,hv⟩ := hdvd t (by simp [xs])
  have hn : d ≠ 0 := fun hz => hg (by rw [hu,hz,zero_mul])
  have hc : C d ∣ A := by
    rw [C_dvd_iff_dvd_coeff]
    intro i
    rcases le_or_gt i A.natDegree with hi|hi
    · apply hdvd
      exact .tail _ (.tail _ (List.mem_map.mpr ⟨i,List.mem_range.mpr (by omega),rfl⟩))
    · rw [coeff_eq_zero_of_natDegree_lt hi]
      exact dvd_zero d
  obtain ⟨W,hw⟩ := hc
  simp only [xs,List.mem_cons,List.mem_map] at hd
  refine ⟨d,u,v,W,hn,?_,hu,hv,hw,?_⟩
  · rcases hd with h|h|⟨i,_,h⟩
    · rwa [h]
    · rwa [h]
    · rw [← h,← coeff_map,ha,coeff_zero]
  intro h1 h2 h3
  have nz (x : R) (hx : d=d*x) (hx' : π x=0) : False := by
    have hh := mul_left_cancel₀ hn ((mul_one d).trans hx)
    rw [← hh,map_one] at hx'
    exact one_ne_zero hx'
  rcases hd with h|h|⟨i,_,h⟩
  · exact nz u (h.trans hu) h1
  · exact nz v (h.trans hv) h2
  · apply nz (W.coeff i)
    · rw [hw,coeff_C_mul] at h
      exact h.symm
    · rw [← coeff_map,h3,coeff_zero]

end MF01.SquareError
