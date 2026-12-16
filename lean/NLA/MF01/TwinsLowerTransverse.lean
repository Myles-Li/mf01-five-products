import NLA.MF01.TwinsTransverse

/-! Read the first transverse row at t and the second at t². The
coefficient of the sixth row is allowed to vanish to arbitrary order. -/
open Polynomial IsLocalRing
namespace MF01.LastGate.ContactLift.Ends.Twins
open Zoom
variable {V : ValuationSubring AlgClosureReal} {c : IntegralUnit V 12 14}
local notation "π" => residue V
variable {f : Frame c} {g : Blocks f} {r : Roots g}
variable {z : Chart r} {H j : ResidueField V} {I Z Q : V[X]} {w : V}
variable {b : ResidueField V}

variable {J L R B : V[X]} {t l k : V}

lemma EndJets.transverse_read (a : EndJets J t L R)
    (hd : J.natDegree≤6) (ht : π t=0) (hl : l= -1+t*k) (hb : B.coeff 7=4*l) :
    AtOrder t (tilt l (project B J) .fifth)
        (π (R.coeff 2)-π (L.coeff 2)-3*π k*π (J.coeff 6)) ∧
    AtOrder (t^2) (transverse l (project B J))
        (2*(π (L.coeff 1)+π (R.coeff 1))-4*π k*(3*π (L.coeff 2)-2*π (R.coeff 2))-
          30*(π k)^2*π (J.coeff 6)) := by
  obtain ⟨he,hf⟩ := transverse_formula hd hb
  obtain ⟨h5,h4,_⟩ := transverse_sums hd
  rw [he,hf,h5,h4,hl]
  simp only [a.left 0 (by decide),a.left 1 (by decide),a.left 2 (by decide),
    a.right 0 (by decide),a.right 1 (by decide),a.right 2 (by decide),Nat.reduceSub,pow_one]
  constructor
  · refine ⟨6*t^2*(R.coeff 0-L.coeff 0)-3*t*(L.coeff 1+R.coeff 1)-L.coeff 2+
        R.coeff 2-3*k*J.coeff 6,by ring,?_⟩
    simp only [map_mul,map_sub,map_add,map_pow,map_ofNat,ht];ring
  let S := 15*t^2*(L.coeff 0-R.coeff 0)+8*t*L.coeff 1+7*t*R.coeff 1+3*L.coeff 2-2*R.coeff 2
  refine ⟨4*t*(L.coeff 0-R.coeff 0)+2*(L.coeff 1+R.coeff 1)-4*k*S+
    10*k^2*(-1+t*k-2)*J.coeff 6,by unfold S;ring,?_⟩
  simp only [S,map_mul,map_sub,map_add,map_pow,map_ofNat,map_neg,map_one,ht];ring

lemma Initial.sixthJ (h : Initial z H j) : π (z.J.coeff 6)=j := by
  rw [← coeff_map,Chart.J,Polynomial.map_mul,Polynomial.map_C,h.lower,coeff_C_mul,
    coeff_X_pow_mul _ 3 3]
  have he := ((Triple.y_monic (ResidueField V)).pow 3).coeff_natDegree
  rw [deg_right] at he
  rw [he,mul_one]

theorem Initial.first_transverse {m : V} {T : V[X]} (h : Initial z H j)
    (a : Basis z.t c.B l m T) :
    ∃ k : V, l= -1+z.t*k ∧ 4*π k=π (z.U.coeff 3)+π (z.W.coeff 3) ∧
      AtOrder z.t (tilt l (project c.B z.J) .fifth)
        (innerTwo z.Q z.W-z.leftTwo-3*π k*j) ∧
      AtOrder (z.t^2) (transverse l (project c.B z.J))
        (2*(((z.U.map π)^2-z.P.map π).coeff 1+((z.W.map π)^2-z.Q.map π).coeff 1)-
          4*π k*(3*z.leftTwo-2*innerTwo z.Q z.W)-30*(π k)^2*j) := by
  obtain ⟨k,hk⟩ := a.linear
  obtain ⟨L,R,hj,hL,hR⟩ := z.lower_jets
  refine ⟨k,hk,?_,?_⟩
  · have he : 4*k=z.U.coeff 3+z.W.coeff 3+z.t^4*(z.b*r.lower.K.coeff 7) := by
      apply mul_left_cancel₀ z.live
      have hh := a.exact7
      rw [z.seventh_exact,hk] at hh
      linear_combination -hh
    have hf := congrArg π he
    simpa only [map_mul,map_add,map_pow,map_ofNat,z.small,zero_pow (by decide : (4:ℕ)≠0),
      zero_mul,add_zero] using hf
  have hr := hj.transverse_read z.degreeJ z.small hk a.exact7
  rw [h.sixthJ] at hr
  simp only [← coeff_map,hL,hR] at hr
  exact hr

end MF01.LastGate.ContactLift.Ends.Twins
