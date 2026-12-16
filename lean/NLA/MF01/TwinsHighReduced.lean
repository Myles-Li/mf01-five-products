import NLA.MF01.TwinsSexticUnits

/-! Eliminate the entire sextic branch, with no assumption that a
root or the comparison of the scales lies in the prime field. -/
open Polynomial IsLocalRing
namespace MF01.LastGate.ContactLift.Ends.Twins
open Zoom
variable {F : Type*} [Field F] {P U D : F[X]} {x y b H : F}

open CrossLift
variable [CharP F 13] {a b c d E M : F}

omit [CharP F 13] in
lemma targets.unscale (ha : a≠0)
    (ht : targets (b*a^6) (E*a^12) (M*a^13) (H*a^10)) : targets b E M H := by
  rcases ht with h|h|h|h
  · left
    apply mul_right_cancel₀ (pow_ne_zero 30 ha)
    linear_combination h
  · right;left
    apply mul_right_cancel₀ (pow_ne_zero 60 ha)
    linear_combination h
  · exact .inr (.inr (.inl ((mul_eq_zero.mp h).resolve_right (pow_ne_zero _ ha))))
  right;right;right
  apply mul_right_cancel₀ (pow_ne_zero 130 ha)
  linear_combination h

def ShortEarly (a b c d H : F) : Prop :=
  (d=0 ∧ line a b c=0 ∧ delta a b≠0 ∧ H= -4*delta a b^5) ∨
  (d≠0 ∧ a=0 ∧ c=0 ∧ b≠0 ∧ H= -2*b*(d-6*b^2)*(d+3*b^2))

theorem EarlyCases.no_six (h : EarlyCases a b c d H)
    (hs : Side 12 P U H 0) (hr : Read P U (four a b c d) H 0)
    (ht : targets ((U^2-P).coeff 2) (highEntry H P U) (rho P U) H) :
    ShortEarly a b c d H := by
  rcases h with he|he|⟨_,ha,x,y,_,_,hf,rfl,hb,hc,hd,_⟩
  · exact .inl he
  · exact .inr he
  obtain ⟨hB,hE,hM,hH⟩ := (hr.sextic_table ha hf hb hc hd).entries hf hs
  rw [hB,hE,hM,hH] at ht
  exact (sextic_coprime hf (targets.unscale ha ht)).elim

section
variable {V : ValuationSubring AlgClosureReal} {c : IntegralUnit V 12 14}
local notation "π" => residue V
variable {f : Frame c} {g : Blocks f} {r : Roots g}
variable {z : Chart r} {H j : ResidueField V} {I Z Q : V[X]} {w : V}
variable {b : ResidueField V}
variable {s v m p q : V} {P U : V[X]} {d : ResidueField V}

variable [CharP (ResidueField V) 13]

def HighReduced (z : Chart r) (H : ResidueField V) : Prop :=
  HighSplit z H ∧ targets z.leftTwo (highEntry H (z.P.map π) (z.U.map π)) z.rhoL H ∧
  ∃ a b c d, Read (z.P.map π) (z.U.map π) (four a b c d) H 0 ∧
    Early a b c d ∧ ShortEarly a b c d H

theorem Measured.high_reduced (h : Measured z H j I Z Q w) (hn : H≠0) :
    HighReduced z H := by
  obtain ⟨hj,_,a,b,c,d,hr,he,hc⟩ := h.early hn
  have hs := h.left
  rw [hj,neg_zero] at hs
  have ht := h.high_targets hn
  exact ⟨h.high_split hn,ht,a,b,c,d,hr,he,hc.no_six hs hr ht⟩

def ReducedHighPairs (c : IntegralUnit V 12 14) : Prop :=
  ∃ (f : Frame c) (g : Blocks f) (r : Roots g) (z : Chart r)
    (H j : ResidueField V) (I Z Q : V[X]) (w : V), Recovered z H j I Z Q w ∧
      (H=0 → LaterInput z j ∧ ∃ u v l k y, Displacements z j Z w u v l k y) ∧
      (H≠0 → HighRight z H ∧ HighReduced z H)

theorem reduced_high_pairs (h : RecoveredPairs c) : ReducedHighPairs c := by
  obtain ⟨f,g,r,z,H,j,I,Z,Q,w,hh,hl,hs⟩ := displaced_pairs h
  exact ⟨f,g,r,z,H,j,I,Z,Q,w,hh,hl,fun hn => ⟨hs hn,hh.high_reduced hn⟩⟩

end

end MF01.LastGate.ContactLift.Ends.Twins
