import NLA.MF01.TwinsChange

/-! If the deviations appeared earlier than t, their first
coefficients would form a nonzero kernel vector. The entire
valuation ring may have arbitrary ramification. -/
open Polynomial IsLocalRing
namespace MF01.LastGate.ContactLift.Ends.Twins
open Zoom
variable {V : ValuationSubring AlgClosureReal}
local notation "π" => residue V


structure CloseInput (a t : V) (P U : V[X]) : Prop where
  live : t≠0
  small : π t=0
  unit : π a≠0
  divides : t∣13
  capP : P.natDegree≤8
  topP : P.coeff 8=1
  capU : U.natDegree≤4
  topU : U.coeff 4=1
  step : (U^2-P).natDegree≤3
  initial : P.map π=baseP (π a)
  five : ∀ i, 5 ≤ i → i≤11 → t∣(P^2-baseP a^2).coeff i
  low : ∀ i, 3 ≤ i → i≤7 → t∣(U^2-P-(baseU a^2-baseP a)).coeff i

variable {P U : V[X]} {a t : V} [CharP (ResidueField V) 13]

lemma CloseInput.lift (h : CloseInput a t P U) :
    ∃ p q, Change a t P U p q := by
  obtain ⟨δ,r,c₁,c₂,c₃,c₄,p,hδ,ht,h1,h2,h3,h4,hp,hn⟩ :=
    Pair.next_scale (P-baseP a) 0 0 0 0 h.live
  have kill (x : V) (hh : (0:V)=δ*x) : π x=0 :=
    by rw [(mul_eq_zero.mp hh.symm).resolve_left hδ,map_zero]
  have hr : π r≠0 := by
    intro hz
    have hn' : p.map π≠0 := by simpa [hz,kill _ h1,kill _ h2,kill _ h3,kill _ h4] using hn
    have hd := congrArg (Polynomial.map π) hp
    rw [Polynomial.map_sub,h.initial,map_baseP,sub_self,
      Polynomial.map_mul,Polynomial.map_C] at hd
    have hd0 := C_eq_zero.mp ((mul_eq_zero.mp hd.symm).resolve_right hn')
    obtain ⟨q,hq⟩ := follow_root h.capU h.topU h.step
      ((show δ∣t from ⟨_,ht⟩).trans h.divides) (show C δ∣P-baseP a from ⟨_,hp⟩)
    have hc : Change a δ P U p q := ⟨hδ,hd0,hp,hq⟩
    obtain ⟨hpd,hqd⟩ := hc.bounds h.capP h.topP h.capU h.topU
    have hv (i : ℕ) (hl : 3 ≤ i) (hu : i≤7) :
        qRow (π a) (p.map π) (q.map π) i=0 := by
      obtain ⟨y,hy⟩ := h.low i hl hu
      rw [ht,mul_assoc] at hy
      rw [hc.readU i hy,map_mul,hz,zero_mul]
    apply hn'
    apply tangent_vanish h.unit hpd _ (tangent_lower hqd
      (hv 3 le_rfl (by decide)) (hv 5 (by decide) (by decide)) (hv 6 (by decide) (by decide))
      (hv 7 (by decide) le_rfl))
    intro i hi hu
    obtain ⟨y,hy⟩ := h.five i hi hu
    rw [ht,mul_assoc] at hy
    rw [hc.readP i hy,map_mul,hz,zero_mul]
  obtain ⟨b,hb⟩ := ((residue_ne_zero_iff_isUnit _).mp hr).exists_right_inv
  have hh : t*b=δ := by rw [ht,mul_assoc,hb,mul_one]
  have hc : P-baseP a=C t*(C b*p) := by rw [← mul_assoc,← map_mul,hh,hp]
  obtain ⟨q,hq⟩ := follow_root h.capU h.topU h.step h.divides (show C t∣P-baseP a from ⟨_,hc⟩)
  exact ⟨C b*p,q,h.live,h.small,hc,hq⟩

end MF01.LastGate.ContactLift.Ends.Twins
