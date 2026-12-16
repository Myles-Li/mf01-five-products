import NLA.MF01.TwinsRightTerms

/-! Use the derivative at one and the exact skew row. No derivative
of the leading coefficient of the complete quotient is required. -/
open Polynomial IsLocalRing
namespace MF01.LastGate.ContactLift.Ends.Twins
open Zoom
variable {R : Type*} [CommRing R]


variable {L B : R[X]}

lemma slope_order_four (hd : L.natDegree≤4) :
    (taylor 1 L).coeff 1=L.coeff 1+2*L.coeff 2+3*L.coeff 3+4*L.coeff 4 := by
  have he : L=pack 5 L.coeff := by
    ext i;rw [coeff_pack]
    split
    · rfl
    exact coeff_eq_zero_of_natDegree_lt (hd.trans_lt (by omega))
  conv_lhs => rw [he]
  simp only [pack,Finset.sum_range_succ,Finset.sum_range_zero,map_add,map_zero,taylor_mul,
    taylor_C,taylor_pow,taylor_X,coeff_add,coeff_C_mul,coeff_X_add_C_pow]
  norm_num [Nat.choose]
  ring

lemma square_rows (hd : L.natDegree≤4) :
    (L^2).coeff 8=L.coeff 4^2 ∧
    (L^2).coeff 6=2*L.coeff 4*L.coeff 2+L.coeff 3^2 ∧
    (L^2).coeff 5=2*L.coeff 4*L.coeff 1+2*L.coeff 3*L.coeff 2 := by
  have hh (n : ℕ) (hn : 4<n) := coeff_eq_zero_of_natDegree_lt (hd.trans_lt hn)
  rw [sq,(leading_pair hd hd).1]
  simp only [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => L.coeff i*L.coeff j)]
  norm_num [Finset.sum_range_succ,hh 5 (by decide),hh 6 (by decide)]
  refine ⟨?_,?_,?_⟩ <;> ring

lemma derivative_test (hd : L.natDegree≤4) (hs : 2*L.coeff 3=B.coeff 7*L.coeff 4) :
    project B (L^2) .fifth+4*project B (L^2) .sixth=
      2*L.coeff 4*(taylor 1 L).coeff 1+L.coeff 4*(B.coeff 7+4)*L.coeff 2+
      L.coeff 4^2*(B.coeff 7^2-3*B.coeff 7-8-B.coeff 5-4*B.coeff 6) := by
  obtain ⟨h8,h6,h5⟩ := square_rows hd
  simp only [project,rem8,coeff_sub,coeff_C_mul,h8,h6,h5,slope_order_four hd]
  linear_combination (L.coeff 2+2*L.coeff 3+B.coeff 7*L.coeff 4-3*L.coeff 4)*hs

end MF01.LastGate.ContactLift.Ends.Twins
