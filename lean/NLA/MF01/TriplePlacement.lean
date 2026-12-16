import NLA.MF01.TripleJet

/-! A common scale with at least one marked unit. -/
open Polynomial IsLocalRing
namespace MF01.LastGate.ContactLift.Ends.Triple
variable {V : ValuationSubring AlgClosureReal} {c : IntegralUnit V 12 14}
variable {f : Frame c} {g : Block f} {r : Roots g} {z : Chart r} {h : Layer z}
local notation "π" => residue V


theorem placement [CharP (ResidueField V) 13] (hh : Terminal z h) :
    ∃ (x : Jet V) (s : V), Placed z x s ∧ x.Seen := by
  let w : Fin 10 → ℕ := ![3,2,9,6,3,10,8,6,9,12]
  let y : Fin 10 → V := ![z.t,z.Q.coeff 4,z.Q.coeff 3+(z.Q.coeff 4)^2,z.Q.coeff 2,
    z.Q.coeff 1,z.step.coeff 0-3*(z.Q.coeff 0)^2,z.step.coeff 1-6*z.Q.coeff 1*z.Q.coeff 0,
    z.step.coeff 2,z.step.coeff 3,z.step.coeff 4]
  have hw : ∀ i, 0<w i := by unfold w;decide
  have hq (i : ℕ) (hi : 0 < i) (hi' : i<5) : π (z.Q.coeff i)=0 := by
    rw [← coeff_map,hh.data.fifth,coeff_add,coeff_X_pow,if_neg hi'.ne,coeff_C,
      if_neg hi.ne',zero_add]
  have hs (i : ℕ) (hi : 0 < i) : π (z.step.coeff i)=0 := by
    rw [← coeff_map,h.step_eq,coeff_C,if_neg hi.ne']
  have hy (i) : π (y i)=0 := by
    fin_cases i
    · exact z.small
    · exact hq 4 (by decide) (by decide)
    · change π (z.Q.coeff 3+(z.Q.coeff 4)^2)=0
      rw [map_add,map_pow,hq 3 (by decide) (by decide),hq 4 (by decide) (by decide)]
      ring
    · exact hq 2 (by decide) (by decide)
    · exact hq 1 (by decide) (by decide)
    · change π (z.step.coeff 0-3*(z.Q.coeff 0)^2)=0
      rw [map_sub,map_mul,map_ofNat,map_pow,← coeff_map,← coeff_map,h.step_eq,coeff_C_zero]
      exact sub_self _
    · change π (z.step.coeff 1-6*z.Q.coeff 1*z.Q.coeff 0)=0
      rw [map_sub,hs 1 (by decide),map_mul,map_mul,hq 1 (by decide) (by decide)]
      ring
    · exact hs 2 (by decide)
    · exact hs 3 (by decide)
    · exact hs 4 (by decide)
  obtain ⟨s,hsn,hss,p,hp,i,hi⟩ := Zoom.normalize V w hw y ⟨0,z.live⟩ hy
  let x : Jet V := ⟨p 1,p 2,p 3,p 4,z.Q.coeff 0,p 5,p 6,p 7,p 8,p 9,p 0⟩
  have hm (i) : y i=s^(w i)*p i := (hp i).trans (mul_comm _ _)
  have ht : z.t=s^3*x.l := hm 0
  have ha : z.Q.coeff 4=s^2*x.a := hm 1
  have hd : z.Q.coeff 1=s^3*x.d := hm 4
  refine ⟨x,s,⟨hsn,hss,ht,?_,?_⟩,?_⟩
  · intro j
    by_cases hj : 5<j
    · obtain ⟨k,rfl⟩ : ∃ k, j=k+6 := ⟨j-6,by omega⟩
      exact coeff_eq_zero_of_natDegree_lt (z.second.degree.trans_lt hj)
    interval_cases j
    · rfl
    · exact hd
    · exact hm 3
    · have hb : z.Q.coeff 3+(z.Q.coeff 4)^2=s^9*x.b := hm 2
      rw [ha] at hb
      exact eq_sub_of_add_eq hb
    · exact ha
    · exact z.second.top
  · intro j
    by_cases hj : 4<j
    · obtain ⟨k,rfl⟩ : ∃ k, j=k+5 := ⟨j-5,by omega⟩
      exact coeff_eq_zero_of_natDegree_lt (z.step_degree.trans_le hj)
    interval_cases j
    · have hu : z.step.coeff 0-3*x.e^2=s^10*x.u := hm 5
      rw [Jet.err];linear_combination hu
    · have hv : z.step.coeff 1-6*z.Q.coeff 1*x.e=s^8*x.v := hm 6
      rw [hd] at hv
      rw [Jet.err];linear_combination hv
    · exact hm 7
    · exact hm 8
    · exact hm 9
  · unfold Jet.Seen
    fin_cases i
    · left;exact hi
    · right;left;exact hi
    · right;right;left;exact hi
    · right;right;right;left;exact hi
    · right;right;right;right;left;exact hi
    · right;right;right;right;right;left;exact hi
    · right;right;right;right;right;right;left;exact hi
    · right;right;right;right;right;right;right;left;exact hi
    · right;right;right;right;right;right;right;right;left;exact hi
    · right;right;right;right;right;right;right;right;right;exact hi

end MF01.LastGate.ContactLift.Ends.Triple
