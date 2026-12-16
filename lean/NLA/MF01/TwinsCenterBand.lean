import NLA.MF01.TwinsOnlyCubics

/-! Exact translation of the gap between degrees eight and eleven.
The coefficients at degrees three and one are deliberately left out
of the correction estimate, since their translation can be earlier. -/
open Polynomial IsLocalRing
namespace MF01.LastGate.ContactLift.Ends.Twins
open Zoom
variable {R : Type*} [CommRing R]
variable {F : R[X]} {a : R}

structure CenterBand (F G : R[X]) (a : R) : Prop where
  top : G.coeff 13=F.coeff 13-14*a*F.coeff 14+1120*a^3
  eleven : G.coeff 11= -12*a*F.coeff 12+78*a^2*F.coeff 13-
    364*a^3*F.coeff 14+17472*a^5
  nine : G.coeff 9= -220*a^3*F.coeff 12+715*a^4*F.coeff 13-
    2002*a^5*F.coeff 14+68640*a^7
  seven : G.coeff 7=F.coeff 7-792*a^5*F.coeff 12+1716*a^6*F.coeff 13-
    3432*a^7*F.coeff 14+91520*a^9
  five : G.coeff 5=F.coeff 5-6*a*F.coeff 6+21*a^2*F.coeff 7-
    792*a^7*F.coeff 12+1287*a^8*F.coeff 13-2002*a^9*F.coeff 14+43680*a^11
  three : G.coeff 3=F.coeff 3-4*a*F.coeff 4+10*a^2*F.coeff 5-20*a^3*F.coeff 6+
    35*a^4*F.coeff 7-220*a^9*F.coeff 12+286*a^10*F.coeff 13-
    364*a^11*F.coeff 14+6720*a^13
  one : G.coeff 1=F.coeff 1-2*a*F.coeff 2+3*a^2*F.coeff 3-4*a^3*F.coeff 4+
    5*a^4*F.coeff 5-6*a^5*F.coeff 6+7*a^6*F.coeff 7-
    12*a^11*F.coeff 12+13*a^12*F.coeff 13-14*a^13*F.coeff 14+224*a^15

set_option maxHeartbeats 2300000 in
lemma center_band (hd : F.natDegree≤16) (ht : F.coeff 16=1)
    (h15 : F.coeff 15=16*a) (hz : ∀ i, 8 ≤ i → i<12 → F.coeff i=0) :
    CenterBand F (taylor (-a) F) a := by
  have he : F=pack 17 F.coeff := by
    ext i
    rw [coeff_pack]
    split
    · rfl
    exact coeff_eq_zero_of_natDegree_lt (hd.trans_lt (by omega))
  rw [congrArg (taylor (-a)) he]
  constructor
  all_goals
    simp only [pack,Finset.sum_range_succ,Finset.sum_range_zero,map_add,map_zero,taylor_mul,
      taylor_C,taylor_pow,taylor_X,coeff_add,coeff_C_mul,coeff_X_add_C_pow,ht,h15,
      hz 8 (by decide) (by decide),hz 9 (by decide) (by decide),
      hz 10 (by decide) (by decide),hz 11 (by decide) (by decide)]
    norm_num [Nat.choose]
    ring

end MF01.LastGate.ContactLift.Ends.Twins
