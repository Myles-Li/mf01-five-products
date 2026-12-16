import NLA.MF01.TwinsLinearTop

/-! The scale of thirteen is forced by the normalized defect, not
assumed when choosing the valuation ring or the two local charts. -/
open Polynomial IsLocalRing
namespace MF01.LastGate.ContactLift.Ends.Twins
open Zoom
variable {V : ValuationSubring AlgClosureReal}
local notation "π" => residue V


structure Signal (t : V) (P : V[X]) (x : ResidueField V) (a b : V)
    (U N : V[X]) (u v y z η : V) : Prop where
  exact_sq : P^2=X^14*quadBase a b+U
  degree : U.natDegree≤7
  linear : π a=x
  small : π b=0
  exact_defect : defect a b U=C (t^2)*N
  top : N.map π=P.map π*C (-10*π u)
  seventh : U.coeff 7=t^2*v
  small7 : π v=0
  sixth : U.coeff 6=t^2*u
  lead6 : π u=7*x^12
  fifth : U.coeff 5=t^2*y
  lead5 : π y=x^13
  fourth : U.coeff 4=t^2*z
  lead4 : π z=9*x^14
  thirteen : (13:V)=t^2*η
  lead13 : π η=11*x^2

variable {t : V} {P T M : V[X]} {x j : ResidueField V} {W : (ResidueField V)[X]}
variable [CharP (ResidueField V) 13]

lemma Compare.signal (h : Compare t 16 6 14 (P^2) T)
    (hd : P.natDegree≤8) (ht : P.coeff 8=1) (hn : T.natDegree<8)
    (he : T=C (t^2)*M) (hu : π (M.coeff 6)=7*x^12)
    (hx : x≠0) (hs : Side 14 (P.map π) W 0 j) (hr : Read (P.map π) W (two x 0) 0 j)
    (hρ : rho (P.map π) W=x^13) :
    ∃ a b U N u v y z η, Signal t P x a b U N u v y z η := by
  have h6 : (short P).coeff 6=t^2*M.coeff 6 := by
    have hh := h.early 6 le_rfl
    rw [he,coeff_C_mul,Nat.sub_self,pow_zero,mul_one] at hh
    rw [short,coeff_pack,if_pos (by decide),hh]
  have h7 : (short P).coeff 7=t^2*(t*M.coeff 7) := by
    rw [short,coeff_pack,if_pos (by decide),h.late 7 (by decide) (by decide),he,coeff_C_mul,
      show 7-6=(1:ℕ) by decide,pow_one,mul_left_comm]
  have hv : π (t*M.coeff 7)=0 := by rw [map_mul,h.small,zero_mul]
  have hh : (short P).natDegree≤7 := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro i hi;rw [short,coeff_pack,if_neg (by omega)]
  have h5 : ((P.map π)^2).coeff 5=0 := by
    apply mul_left_cancel₀ (two_unit13 (F:=ResidueField V))
    linear_combination hs.right_balance
  rw [hs.third_sub (by decide) h5,hs.right_fourth,zero_mul,sub_zero] at hρ
  have h3 : π ((short P).coeff 3)=x^13 := by
    rw [short,coeff_pack,if_pos (by decide),← coeff_map,Polynomial.map_pow,hρ]
  obtain ⟨ha,hb⟩ := hr.linear_square hs
  rw [← Polynomial.map_pow,coeff_map] at ha hb
  obtain ⟨h1,h2,h3'⟩ := hr.linear_top
  have hp := h.quadratic hd ht hn
  obtain ⟨N,hN,hN0⟩ := normalized_defect h.live hd ht hp hh h6 h7 hv
  obtain ⟨y,z,η,hy,hy',hz,hz',hη,hη'⟩ := defect_read hx ha hb hN h6 h7 h3 hu
    (by rw [← coeff_map,hN0,coeff_mul_C,h1]) (by rw [← coeff_map,hN0,coeff_mul_C,h2])
    (by rw [← coeff_map,hN0,coeff_mul_C,h3'])
  exact ⟨_,_,_,N,_,_,y,z,η,hp,hh,ha,hb,hN,hN0,h7,hv,h6,hu,hy,hy',hz,hz',hη,hη'⟩

end MF01.LastGate.ContactLift.Ends.Twins
