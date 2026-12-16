import NLA.MF01.TwinsTangentRows

/-! Seven upper rows and the additional lower relation. The
integer adjugate is used only for a linear identity, with 2 times
the determinant equal to -104776, a unit in characteristic thirteen. -/
open Polynomial IsLocalRing
namespace MF01.LastGate.ContactLift.Ends.Twins
open Zoom
variable {F : Type*} [Field F] [CharP F 13] {x : F} {p : F[X]}


set_option maxHeartbeats 1500000 in
lemma tangent_vanish (hx : x≠0) (hp : p.natDegree≤7)
    (he : ∀ i, 5 ≤ i → i≤11 → pRow x p i=0)
    (hj : -p.coeff 3+6*x^2*p.coeff 5+x^3*p.coeff 6-34*x^4*p.coeff 7=0) : p=0 := by
  have hn : (104776:F)≠0 := by
    exact_mod_cast (show ((104776:ℕ):F)≠0 from fun hz => (by decide : ¬13∣104776)
      ((CharP.cast_eq_zero_iff _ 13 104776).mp hz))
  have hz (i : ℕ) (hi : 7 < i) := coeff_eq_zero_of_natDegree_lt (hp.trans_lt hi)
  have h5 := he 5 (by decide) (by decide)
  have h6 := he 6 (by decide) (by decide)
  have h7 := he 7 (by decide) (by decide)
  have h8 := he 8 (by decide) (by decide)
  have h9 := he 9 (by decide) (by decide)
  have h10 := he 10 (by decide) (by decide)
  have h11 := he 11 (by decide) (by decide)
  simp only [pRow,conv_n] at h5 h6 h7 h8 h9 h10 h11
  norm_num [-mul_eq_zero,Finset.sum_range_succ,baseP,coeff_pack,hz 8 (by decide),hz 9 (by decide),
    hz 10 (by decide),hz 11 (by decide)] at h5 h6 h7 h8 h9 h10 h11
  ext i
  rw [coeff_zero]
  by_cases hi : 7 < i
  · exact hz i hi
  apply mul_left_cancel₀ (mul_ne_zero hn (pow_ne_zero (8+i) hx))
  interval_cases i
  · linear_combination 17888*x^5*h5-8604*x^6*h6-5736*x^7*h7+8008*x^8*h8
        -6416*x^9*h9-7692*x^10*h10+18512*x^11*h11+224*x^11*hj
  · linear_combination 6944*x^5*h5+14560*x^6*h6-7756*x^7*h7+672*x^8*h8
        +8568*x^9*h9-12264*x^10*h10-8652*x^11*h11-2912*x^11*hj
  · linear_combination 5564*x^5*h5+4786*x^6*h6+11922*x^7*h7-6342*x^8*h8
        -3214*x^9*h9+6288*x^10*h10-5816*x^11*h11+1288*x^11*hj
  · linear_combination -1828*x^5*h5+6186*x^6*h6+4124*x^7*h7+9842*x^8*h8
        -6420*x^9*h9-936*x^10*h10+8464*x^11*h11+1008*x^11*hj
  · linear_combination -2552*x^5*h5-764*x^6*h6+8222*x^7*h7+4340*x^8*h8
        +12302*x^9*h9-6236*x^10*h10-6296*x^11*h11-1344*x^11*hj
  · linear_combination -3288*x^5*h5-738*x^6*h6-492*x^7*h7+5838*x^8*h8
        +4272*x^9*h9+14136*x^10*h10-8276*x^11*h11+896*x^11*hj
  · linear_combination -460*x^5*h5-3258*x^6*h6-2172*x^7*h7-2338*x^8*h8
        +4804*x^9*h9+6184*x^10*h10+18408*x^11*h11+1400*x^11*hj
  · linear_combination -540*x^5*h5-408*x^6*h6-272*x^7*h7+672*x^8*h8
        +1084*x^9*h9+2704*x^10*h10-1168*x^11*h11-2912*x^11*hj

end MF01.LastGate.ContactLift.Ends.Twins
