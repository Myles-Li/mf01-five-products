import NLA.MF01.TwinsTail8

/-! Integer relations in the upper octic and its quartic root.
All divisions by two are justified by the unit hypothesis. -/
open Polynomial IsLocalRing
namespace MF01.LastGate.ContactLift.Ends.Twins
open Zoom
variable {R : Type*} [CommRing R]

variable {P W : R[X]} {u v : R}


lemma tail8_lower (h2 : IsUnit (2:R)) (hd : W.natDegree≤4) (ht : W.coeff 4=1)
    (hs : (W^2-tail8 u v).natDegree≤3) :
    W.coeff 3=2*u ∧
    (W^2-tail8 u v).coeff 3= -56*u^5+280*u^3*v-42*u*v^2 := by
  have h7 := coeff_eq_zero_of_natDegree_lt (hs.trans_lt (by decide : 3<7))
  have h6 := coeff_eq_zero_of_natDegree_lt (hs.trans_lt (by decide : 3<6))
  have h5 := coeff_eq_zero_of_natDegree_lt (hs.trans_lt (by decide : 3<5))
  have h4 := coeff_eq_zero_of_natDegree_lt (hs.trans_lt (by decide : 3<4))
  have hz (i : ℕ) (hi : 4 < i) := coeff_eq_zero_of_natDegree_lt (hd.trans_lt hi)
  simp only [sq W,coeff_sub,conv_n] at h7 h6 h5 h4 ⊢
  norm_num [-mul_eq_zero,Finset.sum_range_succ,tail8,coeff_pack,ht,hz 5 (by decide),
    hz 6 (by decide),hz 7 (by decide)] at h7 h6 h5 h4 ⊢
  have h3 : W.coeff 3=2*u := by
    apply h2.mul_right_inj.mp;linear_combination h7
  refine ⟨h3,?_⟩
  rw [h3] at h6 h5 h4 ⊢
  have hv : W.coeff 2=v-2*u^2 := by
    apply h2.mul_right_inj.mp;linear_combination h6
  rw [hv] at h5 h4 ⊢
  have hu : W.coeff 1=4*u^3-6*u*v := by
    apply h2.mul_right_inj.mp;linear_combination h5
  rw [hu] at h4 ⊢
  linear_combination 2*u*h4

noncomputable def weight6 (u v : R) :=
  -500367360*u^4*v+320102400*u^2*v^2-9141760*v^3
noncomputable def weight2 (u v : R) := -427560*u^2+506475*v

set_option maxHeartbeats 1000000 in
lemma tail8_identity (u v : R) :
    let F := tail8 u v^2
    59719*(2*F.coeff 5-3*(2*u)*F.coeff 6)=
      weight6 u v*(-56*u^5+280*u^3*v-42*u*v^2)+weight2 u v*F.coeff 7 := by
  simp only [sq (tail8 u v),conv_n]
  norm_num [Finset.sum_range_succ,tail8,coeff_pack,weight6,weight2]
  ring

end MF01.LastGate.ContactLift.Ends.Twins
