import NLA.MF01.TripleJetUnit

/-! Read the normalized lower error in the valuation ring and
in the original coordinates. -/
open Polynomial IsLocalRing
namespace MF01.LastGate.ContactLift.Ends.Triple
variable {V : ValuationSubring AlgClosureReal} {c : IntegralUnit V 12 14}
variable {f : Frame c} {g : Block f} {r : Roots g} {z : Chart r} {h : Layer z}
local notation "π" => residue V


structure Located {z : Chart r} {h : Layer z} (hh : Terminal z h) (x : Jet V) (s : V)
    : Prop extends Placed z x s where
  seen : x.Seen

variable [CharP (ResidueField V) 13]
variable {hh : Terminal z h} {x : Jet V} {s : V}

theorem locate (hh : Terminal z h) : ∃ x s, Located hh x s := by
  obtain ⟨x,s,hm,hs⟩ := placement hh
  exact ⟨x,s,hm,hs⟩

namespace Located
variable (m : Located hh x s)
include m

lemma unit : π x.l≠0 := (m.toPlaced.system hh).unit (m.seen.map π)

lemma values :
    π x.d=5*π x.l*z.e ∧ π x.w=(π x.l)^2*z.e^2 ∧
      π x.j=6*(π x.l)^3*z.e^2 ∧ π x.k=(π x.l)^4*z.e^2 := by
  rw [← m.toPlaced.E]
  have h' := (m.toPlaced.system hh).values
  exact ⟨h'.d,h'.w,h'.j,h'.k⟩

lemma ten : z.t^10∣f.b := by
  obtain ⟨n,hn,_⟩ := m.toPlaced.factor
  obtain ⟨a,ha⟩ := ((residue_ne_zero_iff_isUnit _).mp m.unit).exists_right_inv
  refine ⟨n*a^4,?_⟩
  rw [hn,m.t,mul_pow,← pow_mul]
  calc
    _ = s^30*x.l^6*n*(x.l*a)^4 := by rw [ha,one_pow,mul_one]
    _ = _ := by ring

set_option linter.unusedSimpArgs false in
lemma lower (i : ℕ) (hi : i<5) :
    π (x.lower s i)=(π x.l)^4*z.e^2*((![3,4,1,6,1] : Fin 5 → ResidueField V) ⟨i,hi⟩) := by
  obtain ⟨hd,hw,hj,hk⟩ := m.values
  interval_cases i
  · change _ = (π x.l)^4*z.e^2*3
    simp only [Jet.lower,map_pow,map_add,map_mul,map_ofNat,m.small,zero_pow (by decide : (10:ℕ)≠0),m.toPlaced.E]
    ring
  · change _ = (π x.l)^4*z.e^2*4
    simp only [Jet.lower,map_pow,map_add,map_mul,map_ofNat,m.small,zero_pow (by decide : (5:ℕ)≠0),hd,m.toPlaced.E]
    linear_combination 2*(π x.l)^4*z.e^2*(Outer.thirteen (R:=ResidueField V))
  · change _ = (π x.l)^4*z.e^2*1
    simp only [Jet.lower,map_pow,map_add,map_mul,map_ofNat,hw]
    ring
  · change _ = (π x.l)^4*z.e^2*6
    simp only [Jet.lower,map_pow,map_add,map_mul,map_ofNat,hj]
    ring
  · change _ = (π x.l)^4*z.e^2*1
    simp only [Jet.lower,map_pow,map_add,map_mul,map_ofNat,hk]
    ring

end Located
end MF01.LastGate.ContactLift.Ends.Triple
