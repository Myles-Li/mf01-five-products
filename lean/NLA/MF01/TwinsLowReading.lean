import NLA.MF01.TwinsMiddleSum

/-! The same three exact low rows apply at both endpoints. -/
open Polynomial IsLocalRing
namespace MF01.LastGate.ContactLift.Ends.Twins
open Zoom
variable {V : ValuationSubring AlgClosureReal}
local notation "π" => residue V


variable {t : V} {B L U W M F R K Z E q N : V[X]}

def LowReading (t : V) (Z E q F N : V[X]) : Prop :=
  ∃ k₁ k₂ k₃ : V,
    Z.coeff 1=t^2*k₁ ∧
    Z.coeff 2=t*(E.coeff 2*F.coeff 0-q.coeff 2*N.coeff 0)+t^2*k₂ ∧
    Z.coeff 3=E.coeff 3*F.coeff 0-q.coeff 3*N.coeff 0+
      t*(E.coeff 2*F.coeff 1-q.coeff 2*N.coeff 1)+t^2*k₃

lemma read_low (ht : t≠0) (hu : Fits t 4 U q)
    (hm : ∀ i, i≤4 → M.coeff i=E.coeff i*t^(4-i))
    (hh : X^6∣U*N+C t*Z-M*F-C (t^3)*R) :
    LowReading t Z E q F N := by
  let k (i : ℕ) := R.coeff (i+1)+E.coeff 1*F.coeff i-q.coeff 1*N.coeff i+
    t*(E.coeff 0*F.coeff (i+1)-q.coeff 0*N.coeff (i+1))
  have eq (i : ℕ) (hi : i<6) := X_pow_dvd_iff.mp hh i hi
  refine ⟨k 0,k 1,k 2,?_,?_,?_⟩
  · have h := eq 1 (by decide)
    rw [coeff_sub,coeff_sub,coeff_add,coeff_C_mul,coeff_C_mul,conv_n,conv_n M] at h
    norm_num only [Finset.sum_range_succ,Finset.sum_range_zero,Nat.reduceSub,hu.coeff,
      hm 0 (by decide),hm 1 (by decide)] at h
    apply mul_left_cancel₀ ht
    unfold k
    linear_combination h
  · have h := eq 2 (by decide)
    rw [coeff_sub,coeff_sub,coeff_add,coeff_C_mul,coeff_C_mul,conv_n,conv_n M] at h
    norm_num only [Finset.sum_range_succ,Finset.sum_range_zero,Nat.reduceSub,hu.coeff,
      hm 0 (by decide),hm 1 (by decide),hm 2 (by decide)] at h
    apply mul_left_cancel₀ ht
    unfold k
    linear_combination h
  · have h := eq 3 (by decide)
    rw [coeff_sub,coeff_sub,coeff_add,coeff_C_mul,coeff_C_mul,conv_n,conv_n M] at h
    norm_num only [Finset.sum_range_succ,Finset.sum_range_zero,Nat.reduceSub,hu.coeff,
      hm 0 (by decide),hm 1 (by decide),hm 2 (by decide),hm 3 (by decide)] at h
    apply mul_left_cancel₀ ht
    unfold k
    linear_combination h

lemma product_read (ht : t≠0) (hu : Fits t 4 U q)
    (hm : ∀ i, i≤4 → M.coeff i=E.coeff i*t^(4-i))
    (hh : X^6∣B*L+C t*Z-M*F-C (t^3)*R)
    (hb : B-U*W=C (t^5)*K) : LowReading t Z E q F (W*L) := by
  apply read_low (R:=R-C (t^2)*K*L) ht hu hm
  convert hh using 1
  simp only [map_pow] at hb ⊢
  linear_combination -L*hb

end MF01.LastGate.ContactLift.Ends.Twins
