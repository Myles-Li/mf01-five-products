import NLA.MF01.TwinsHighSplit

/-! Both nonzero right inputs give the same fifth-power constraints on
the transverse entries. The last alternative uses the cubic remainder. -/
open Polynomial IsLocalRing
namespace MF01.LastGate.ContactLift.Ends.Twins
open Zoom
variable {F : Type*} [Field F] {P U D : F[X]} {x y b H : F}

variable [CharP F 13]

lemma ShortTwo.high_axis (h : ShortTwo P U 0 y) :
    highEntry (10*y^5) P U=2*y^6 := by
  obtain ⟨p0,p1,p2,p3,p4,_,_,_,_,_,u2,u3⟩ := h.axis
  simp only [highEntry,sq P,conv_n,Finset.sum_range_succ,Finset.sum_range_zero,Nat.reduceSub,
    zero_add,p0,p1,p2,p3,p4,u2,u3]
  linear_combination 46*y^6*(Outer.thirteen (R:=F))

lemma ShortTwo.high_inclined (h : ShortTwo P U x (6*x^2)) :
    highEntry (x^10) P U=2*x^12 := by
  obtain ⟨p0,p1,p2,p3,p4,_,_,_,_,_,u2,u3⟩ := h.inclined
  simp only [highEntry,sq P,conv_n,Finset.sum_range_succ,Finset.sum_range_zero,Nat.reduceSub,
    zero_add,p0,p1,p2,p3,p4,u2,u3]
  linear_combination 6*x^12*(Outer.thirteen (R:=F))

def targets (B E M H : F) : Prop :=
  B^5=2*H^3 ∨ E^5=6*H^6 ∨ M=0 ∨ M^10=9*H^13

section
variable {V : ValuationSubring AlgClosureReal} {c : IntegralUnit V 12 14}
local notation "π" => residue V
variable {f : Frame c} {g : Blocks f} {r : Roots g}
variable {z : Chart r} {H j : ResidueField V} {I Z Q : V[X]} {w : V}
variable {b : ResidueField V}
variable {s v m p q : V} {P U : V[X]} {d : ResidueField V}

variable [CharP (ResidueField V) 13]

theorem HighRight.powers (h : HighRight z H) :
    (innerTwo z.Q z.W)^5=2*H^3 ∧ (highEntry H (z.Q.map π) (z.W.map π))^5=6*H^6 ∧
    (z.rhoR=0 ∨ z.rhoR^10=9*H^13) := by
  have hp := Outer.thirteen (R:=ResidueField V)
  rcases h with ⟨y,_,hr,hB,hH,hρ⟩|⟨x,_,hr,hB,hH,hρ⟩
  · rw [hB,hH,hr.high_axis]
    exact ⟨by linear_combination 1139*y^15*hp,by linear_combination -461536*y^30*hp,.inl hρ⟩
  rw [hB,hH,hr.high_inclined,hρ]
  exact ⟨by linear_combination 598*x^30*hp,by linear_combination 2*x^60*hp,
    .inr (by linear_combination 268214184*x^130*hp)⟩

theorem Measured.high_targets (h : Measured z H j I Z Q w) (hn : H≠0) :
    targets z.leftTwo (highEntry H (z.P.map π) (z.U.map π)) z.rhoL H := by
  obtain ⟨hB,hE,hM⟩ := (h.high_right hn).powers
  rcases h.high_split hn with he|he|he
  · exact .inl (by rwa [he])
  · exact .inr (.inl (by rwa [he]))
  right;right
  rw [eq_neg_of_add_eq_zero_left he,Even.neg_pow (by decide : Even 10)]
  exact hM.imp_left neg_eq_zero.mpr

end

end MF01.LastGate.ContactLift.Ends.Twins
