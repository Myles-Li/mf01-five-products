import NLA.MF01.TwinsLowerMod

/-! The right quartic controls the one unmeasured lower coefficient
on the left. The control is divisibility by t in the original ring. -/
open Polynomial IsLocalRing
namespace MF01.LastGate.ContactLift.Ends.Twins
open Zoom
variable {V : ValuationSubring AlgClosureReal} {c : IntegralUnit V 12 14}
local notation "π" => residue V
variable {f : Frame c} {g : Blocks f} {r : Roots g}
variable {z : Chart r} {H j : ResidueField V} {I Z Q : V[X]} {w : V}
variable {x : ResidueField V} {L : V[X]}
variable {a β η : V}


lemma Chart.lower_sum (z : Chart r) :
    z.t∣(z.U^2-z.P).coeff 3+(z.W^2-z.Q).coeff 3 := by
  let M := Ideal.span ({z.t} : Set V)
  have ht : Ideal.Quotient.mk M z.t=0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr (dvd_refl _))
  apply Ideal.mem_span_singleton.mp
  apply (Ideal.Quotient.eq_zero_iff_mem (I:=M)).mp
  rw [map_add]
  exact z.lower_mod _ ht

variable [CharP (ResidueField V) 13]

lemma RamifiedData.lower (d : RamifiedData z x a β η) :
    C z.t∣z.W-baseW a ∧ z.t∣(z.U^2-z.P).coeff 3-10*a^5 := by
  obtain ⟨U,N,u,v,y,k,hs⟩ := d.full
  have he := congrArg (taylor (1:V)) r.lower.sqQ
  rw [map_sub,taylor_pow,taylor_mul,taylor_C] at he
  have hq := step_degree z.live z.fitQ z.fitW he
    (by rw [natDegree_taylor];exact r.lower.degD)
  obtain ⟨hw,hr⟩ := hs.lower z.fitQ.degree z.fitQ.top z.fitW.degree z.fitW.top hq
  obtain ⟨p,hp⟩ := hr
  obtain ⟨k,hk⟩ := z.lower_sum
  refine ⟨hw,k-p-5*z.t*η*a^5,?_⟩
  linear_combination hk-hp-5*a^5*d.exact13

lemma Single.near (s : Single z j I w x L) (h : OneTest z H j I Z Q w)
    (d : RamifiedData z x a β η) (hj : j≠0) :
    CloseInput a z.t z.P z.U := by
  have hH := (mul_eq_zero.mp h.separate).resolve_right hj
  subst H
  have h13 : z.t∣13 := ⟨z.t*η,by rw [d.exact13,pow_two,mul_assoc]⟩
  have hs := step_degree z.live z.fitP z.fitU r.lower.sqP r.lower.degT
  refine ⟨z.live,z.small,d.lift.trans_ne s.live,h13,z.fitP.degree,z.fitP.top,z.fitU.degree,
    z.fitU.top,hs,by rw [d.lift];exact s.left.center_oct h.left,(s.left_rows h d).all,?_⟩
  intro i hi _
  rw [coeff_sub]
  by_cases he : i=3
  · rw [he,(baseU_rows a).1];exact d.lower.2
  rw [coeff_eq_zero_of_natDegree_lt (hs.trans_lt (by omega : 3 < i)),zero_sub]
  exact dvd_neg.mpr (h13.trans (baseU_high _ _ (by omega)))

end MF01.LastGate.ContactLift.Ends.Twins
