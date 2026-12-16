import NLA.MF01.TwinsQuiet

/-! The three alternatives are exhaustive, including the boundary
where the right block has no visible displacement. -/
open Polynomial IsLocalRing
namespace MF01.LastGate.ContactLift.Ends.Twins
variable {V : ValuationSubring AlgClosureReal} {c : IntegralUnit V 12 14}
local notation "π" => residue V
variable {f : Frame c} {g : Blocks f} {r : Roots g}

structure Split (z : Chart r) (H j : ResidueField V) : Prop extends Initial z H j where
  first : ∃ a b c d, Read (z.P.map π) (z.U.map π) (four a b c d) H (-j)
  second : ∃ a b, Read (z.Q.map π) (z.W.map π) (two a b) H j ∧ Factors a b H j ∧
    ((H≠0 ∧ j=0 ∧ b≠0 ∧ (a=0 ∨ b=6*a^2)) ∨
     (j≠0 ∧ H=0 ∧ a≠0 ∧ (b=0 ∨ b= -3*a^2)) ∨
     (H=0 ∧ j=0 ∧ a=0 ∧ b=0 ∧ z.Q.map π=X^8 ∧ z.P.map π≠X^8))
  separate : H*j=0
  delay : π z.a=0 ∨ π z.b=0

variable [CharP (ResidueField V) 13]

theorem Initial.split {H j : ResidueField V} {z : Chart r} (h : Initial z H j) :
    Split z H j := by
  have hs := h.right.separate
  refine ⟨h,h.left.left,?_,hs,?_⟩
  · obtain ⟨a,b,hr⟩ := h.right.right
    have hf := hr.factors
    refine ⟨a,b,hr,hf,?_⟩
    by_cases hH : H=0
    · right
      by_cases hj : j=0
      · obtain ⟨ha,hb⟩ := hf.quiet hH hj
        have hq := h.right.quiet hH hj
        exact .inr ⟨hH,hj,ha,hb,hq,h.marked.resolve_right (not_ne_iff.mpr hq)⟩
      exact .inl ⟨hj,hf.low_case hj⟩
    exact .inl ⟨hH,hf.high_case hH⟩
  rcases mul_eq_zero.mp hs with hH|hj
  · have hv := h.upper
    rw [hH,map_zero,zero_mul] at hv
    exact .inl (C_eq_zero.mp ((mul_eq_zero.mp hv).resolve_right f.live))
  have hv := h.lower
  rw [hj,map_zero,zero_mul] at hv
  exact .inr (C_eq_zero.mp ((mul_eq_zero.mp hv).resolve_right f.liveJ))

def Classified (c : IntegralUnit V 12 14) : Prop :=
  ∃ (f : Frame c) (g : Blocks f) (r : Roots g) (z : Chart r) (H j : ResidueField V), Split z H j

theorem classify (h : Scaled c) : Classified c := by
  obtain ⟨f,g,r,z,H,j,hh⟩ := h
  exact ⟨f,g,r,z,H,j,hh.split⟩

end MF01.LastGate.ContactLift.Ends.Twins
