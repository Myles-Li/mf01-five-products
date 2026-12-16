import NLA.MF01.TwinsFlexible

/-! Normalize the actual right octic and quartic a second time.
A mark on the quartic also forces a nontrivial octic. -/
open Polynomial IsLocalRing
namespace MF01.LastGate.ContactLift.Ends.Twins
open Zoom
variable {V : ValuationSubring AlgClosureReal} {c : IntegralUnit V 12 14}
local notation "π" => residue V
variable {f : Frame c} {g : Blocks f} {r : Roots g}
variable {z : Chart r} {H j : ResidueField V} {I Z Q : V[X]} {w : V}
variable {s v δ : V} {P U : V[X]} {x y : ResidueField V}


structure InnerRight (z : Chart r) (s : V) (P U : V[X]) : Prop where
  live : s≠0
  small : π s=0
  octic : Fits s 8 z.Q P
  quartic : Fits s 4 z.W U
  step : (U^2-P).natDegree≤3
  seen : P.map π≠X^8

lemma inner_pure [CharP (ResidueField V) 13] (hu : U.natDegree≤4) (hu' : U.coeff 4=1)
    (hd : (U^2-P).natDegree≤3) (hp : P.map π=X^8) : U.map π=X^4 := by
  have hm : (U.map π).coeff 4=1 := by rw [coeff_map,hu',map_one]
  have hn : (U.map π).natDegree≤4 := natDegree_map_le.trans hu
  apply unique_part two_unit13 (monic_of_natDegree_le_of_coeff_eq_one 4 hn hm)
    (natDegree_eq_of_le_of_coeff_ne_zero hn (hm.trans_ne one_ne_zero))
    (monic_X.pow 4) (natDegree_X_pow 4)
  rw [← pow_mul,show (4:ℕ)*2=8 by decide,← hp,← Polynomial.map_pow,← Polynomial.map_sub]
  exact (natDegree_map_le.trans hd).trans_lt (by decide)

theorem Flexible.inner [CharP (ResidueField V) 13] (h : Flexible z I)
    (h4 : ((z.P.map π)^2).coeff 4≠0) (hq : z.Q.map π=X^8) :
    ∃ s P U, InnerRight z s P U := by
  obtain ⟨hm,hn⟩ := stretch_monic z.fitQ
  obtain ⟨hm',hn'⟩ := stretch_monic z.fitW
  have hw := inner_pure z.fitW.degree z.fitW.top z.stepR hq
  let wt : Fin 8 ⊕ Fin 4 → ℕ := Sum.elim (fun i => 8-i.val) (fun i => 4-i.val)
  let val : Fin 8 ⊕ Fin 4 → V := Sum.elim (fun i => z.Q.coeff i) (fun i => z.W.coeff i)
  have hwt (i) : 0<wt i := by
    rcases i with i|i <;> simp only [wt,Sum.elim_inl,Sum.elim_inr] <;> omega
  have hz (i) : π (val i)=0 := by
    rcases i with i|i
    · exact small_left hq i
    exact small_left hw i
  have hx : ∃ i, val i≠0 := by
    by_contra! hh
    exact h.not_pure h4 (pure hm hn (fun i => hh (.inl i)))
  obtain ⟨s,hs,hs0,y,hy,i,hi⟩ := Zoom.normalize V wt hwt val hx hz
  obtain ⟨D,hD⟩ := fit (t:=s) (f:=fun j => y (.inl j)) hm hn (fun j => hy (.inl j))
  obtain ⟨E,hE⟩ := fit (t:=s) (f:=fun j => y (.inr j)) hm' hn' (fun j => hy (.inr j))
  have hd := step_degree (b:=1) (D:=z.W^2-z.Q) hs hD hE (by rw [map_one,one_mul])
    (z.stepR.trans_lt (by decide))
  refine ⟨s,D,E,hs,hs0,hD,hE,hd,?_⟩
  specialize hy i
  rw [hi] at hy
  rcases i with i|i
  · exact Triple.marked_coeff hs hD i hy
  exact fun hp => Triple.marked_coeff hs hE i hy (inner_pure hE.degree hE.top hd hp)

end MF01.LastGate.ContactLift.Ends.Twins
