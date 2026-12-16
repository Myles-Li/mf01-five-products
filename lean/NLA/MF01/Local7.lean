import NLA.MF01.Normalize7
import NLA.MF01.OrdinaryEnd7

/-! Two types at unit endpoint distance cannot be images of a candidate. -/
open Polynomial IsLocalRing
namespace MF01.Hermite7
open Hermite19 (K)

lemma H_mod {F : Type*} [Field F] [CharP F 7] (z : F) :
    H z = X^28+C (6*z^7)*X^21 := by
  have he : (7:F) = 0 := by exact_mod_cast CharP.cast_eq_zero F 7
  have k0 : (-1776060:F) = 1 := by linear_combination (-253723) * he
  have k1 : (-12892880:F) = 0 := by linear_combination (-1841840) * he
  have k2 : (-40166280:F) = 0 := by linear_combination (-5738040) * he
  have k3 : (-69621552:F) = 0 := by linear_combination (-9945936) * he
  have k4 : (-72522450:F) = 0 := by linear_combination (-10360350) * he
  have k5 : (-45405360:F) = 0 := by linear_combination (-6486480) * he
  have k6 : (-15823080:F) = 0 := by linear_combination (-2260440) * he
  have k7 : (-2368080:F) = 6 := by linear_combination (-338298) * he
  rw [H,k0,k1,k2,k3,k4,k5,k6,k7]
  simp

variable {V : ValuationSubring K} [CharP (ResidueField V) 7]
local notation "π" => residue V

def Excluded (u : Input V) : Prop :=
  u.z = 1 ∧ π u.g = 0 ∧
  (cubic (π u.r) (π u.s) (π u.t) = X^3 ∨
    ∃ c : ResidueField V, c^2+c-1 = 0 ∧
      cubic (π u.r) (π u.s) (π u.t) = X*(X-C c)^2)

theorem avoid (u : Input V) : ¬ Excluded u := by
  rintro ⟨hz,hg,hr⟩
  have hs := u.rows
  rw [hz,map_one] at hs
  have hH : (H (1:V)).map π = Sep7.h := by
    rw [H_map,map_one,H_mod,one_pow,mul_one,map_ofNat];rfl
  obtain ⟨hm,hd⟩ := cubic_props u.r u.s u.t
  rcases hr with h|⟨c,hc,h⟩
  · exact Sep7.triple_impossible π (two V) hm hd ((cubic_map π _ _ _).trans h)
      u.hg hg hH hs
  · exact Sep7.ordinary_impossible π (two V) hm ((cubic_map π _ _ _).trans h)
      hc u.hg hg hH hs

theorem remaining (h : Candidate 8 21) :
    ∃ U : ValuationSubring K, CharP (ResidueField U) 7 ∧
      ∃ u : Input U, ¬ Excluded u := by
  obtain ⟨U,hU,⟨u⟩⟩ := chart_of_candidate h
  exact ⟨U,hU,u,avoid u⟩

end MF01.Hermite7
