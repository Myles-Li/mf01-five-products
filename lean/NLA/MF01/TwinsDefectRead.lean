import NLA.MF01.TwinsNormalDefect

/-! Read the next three rows in the original ring. Row five
now has a factor of thirteen on the unknown side. Its companion
coefficient is a unit in exactly the branch under consideration. -/
open Polynomial IsLocalRing
namespace MF01.LastGate.ContactLift.Ends.Twins
open Zoom
variable {V : ValuationSubring AlgClosureReal}
local notation "π" => residue V


variable {P U N : V[X]} {t a b u v : V} {x : ResidueField V}

lemma solve_entry {c y z : V} (hc : π c≠0) (he : c*y=t^2*z) :
    ∃ r : V, y=t^2*r ∧ π c*π r=π z := by
  obtain ⟨d,hd⟩ := ((residue_ne_zero_iff_isUnit _).mp hc).exists_right_inv
  refine ⟨d*z,?_,?_⟩
  · linear_combination d*he-y*hd
  rw [← map_mul,← mul_assoc,hd,one_mul]

variable [CharP (ResidueField V) 13]

lemma defect_read (hx : x≠0) (ha : π a=x) (hb : π b=0)
    (he : defect a b U=C (t^2)*N)
    (h6 : U.coeff 6=t^2*u) (h7 : U.coeff 7=t^2*v)
    (h3 : π (U.coeff 3)=x^13) (hu : π u=7*x^12)
    (hn7 : π (N.coeff 7)=7*x*(-10*π u))
    (hn6 : π (N.coeff 6)=21*x^2*(-10*π u))
    (hn5 : π (N.coeff 5)=35*x^3*(-10*π u)) :
    ∃ y z η : V, U.coeff 5=t^2*y ∧ π y=x^13 ∧ U.coeff 4=t^2*z ∧ π z=9*x^14 ∧
      (13:V)=t^2*η ∧ π η=11*x^2 := by
  have hh (i : ℕ) := congrArg (fun D : V[X] => D.coeff (i+2)) he
  simp only [defect_row,coeff_C_mul] at hh
  have hp := Outer.thirteen (R:=ResidueField V)
  have h11 : π (11:V)≠0 := by
    rw [map_ofNat]
    exact_mod_cast (show ((11:ℕ):ResidueField V)≠0 from fun hz => (by decide : ¬13∣11)
      ((CharP.cast_eq_zero_iff _ 13 11).mp hz))
  have h12 : π (12:V)≠0 := by
    rw [map_ofNat]
    exact_mod_cast (show ((12:ℕ):ResidueField V)≠0 from fun hz => (by decide : ¬13∣12)
      ((CharP.cast_eq_zero_iff _ 13 12).mp hz))
  have h5 : 11*U.coeff 5=t^2*(-9*a*u-7*b*v-N.coeff 7) := by
    have h := hh 5
    norm_num only [Nat.cast_ofNat,Nat.reduceAdd,h6,h7] at h
    linear_combination -h
  obtain ⟨y,hy,hyr⟩ := solve_entry h11 h5
  have hy' : π y=x^13 := by
    apply mul_left_cancel₀ h11
    simp only [map_sub,map_mul,map_neg,map_ofNat,ha,hb,hn7,hu] at hyr ⊢
    linear_combination hyr+32*x^13*hp
  have h4 : 12*U.coeff 4=t^2*(-10*a*y-8*b*u-N.coeff 6) := by
    have h := hh 4
    norm_num only [Nat.cast_ofNat,Nat.reduceAdd,h6,hy] at h
    linear_combination -h
  obtain ⟨z,hz,hzr⟩ := solve_entry h12 h4
  have hz' : π z=9*x^14 := by
    apply mul_left_cancel₀ h12
    simp only [map_sub,map_mul,map_neg,map_ofNat,ha,hb,hn6,hu,hy'] at hzr ⊢
    linear_combination hzr+104*x^14*hp
  have hη : U.coeff 3*13=t^2*(-11*a*z-9*b*y-N.coeff 5) := by
    have h := hh 3
    norm_num only [Nat.cast_ofNat,Nat.reduceAdd,hz,hy] at h
    linear_combination -h
  have hn := h3.trans_ne (pow_ne_zero 13 hx)
  obtain ⟨η,hr,hr'⟩ := solve_entry hn hη
  refine ⟨y,z,η,hy,hy',hz,hz',hr,?_⟩
  apply mul_left_cancel₀ hn
  simp only [map_sub,map_mul,map_neg,map_ofNat,ha,hb,hn5,hu,h3,hy',hz'] at hr' ⊢
  linear_combination hr'+180*x^15*hp

end MF01.LastGate.ContactLift.Ends.Twins
