import NLA.MF01.UnitClass7
import NLA.MF01.ExtraEnd7

/-! With distinct reduced endpoints the free cubic must be in one of three
families, each of which fails to lift. -/

open Polynomial IsLocalRing
namespace MF01.Hermite7
open Hermite19 (K)
open Sat7

variable {F : Type*} [Field F] [CharP F 7]

lemma header_eq (z r s t g : F) :
    X^21*cubic r s t*(X+C z)^8+C g*H z =
    header z (r+z) (s+r*z) (t+s*z) (g+t*z) := by
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  rw [H_mod,show (X+C z)^8 = (X+C z)^7*(X+C z) by ring,add_pow_char]
  simp only [header,cubic,map_add,map_mul,map_sub,map_pow,map_ofNat]
  ring

lemma ordinary_root (r s t : F)
    (hb : s+r=3*(r+1)^2)
    (hc : t+s+(r+1)^2-(r+1)+2=0) (hq : (r+1)^2+3*(r+1)+6=0) :
    ∃ c : F, c^2+c-1=0 ∧ cubic r s t = X*(X-C c)^2 := by
  have h7 := seven (K:=F)
  have ht : t=0 := by
    linear_combination hc - hb - 4*hq + (2*(r+1)+3)*h7
  have hs : s=(3*r)^2 := by
    linear_combination hb - 6*hq + (5*(r+1)+4)*h7
  have hr : r= -(3*r)-(3*r) := by linear_combination r*h7
  refine ⟨3*r,?_,?_⟩
  · linear_combination 9*hq + (-6*(r+1)-7)*h7
  · rw [cubic,ht,hs,congrArg C hr,map_zero,map_pow,map_sub,map_neg]
    ring

variable {V : ValuationSubring K} [CharP (ResidueField V) 7]
local notation "π" => residue V

lemma Input.reduced (u : Input V) :
    Six (header (π u.z) (π u.r+π u.z) (π u.s+π u.r*π u.z)
      (π u.t+π u.s*π u.z) (π u.g+π u.t*π u.z))
      (u.S.map π) (u.B.map π) (u.L.map π) (u.E.map π) := by
  have h := u.rows.map π
  rw [Polynomial.map_add,Polynomial.map_mul,Polynomial.map_mul,Polynomial.map_mul,
    Polynomial.map_pow,Polynomial.map_pow,Polynomial.map_add,Polynomial.map_X,
    Polynomial.map_C,Polynomial.map_C,H_map,cubic_map,header_eq] at h
  exact h

lemma Input.no_unit (u : Input V) (hz : u.z = 1) : False := by
  have h := u.reduced
  rw [hz,map_one,mul_one,mul_one,mul_one] at h
  rcases first h with ha|hb
  · have hr : π u.r = 0 := by linear_combination ha
    rw [ha,hr,add_zero] at h
    obtain ⟨hs,ht,hg⟩ := classA h
    rw [hs,add_zero] at ht
    rw [ht,add_zero] at hg
    exact avoid u ⟨hz,hg,.inl (by simp [cubic,hr,hs,ht])⟩
  rw [hb] at h
  obtain ⟨ha,hc,hg⟩ := classB h
  have hg' : π u.g = 0 := by linear_combination hg + hb
  rcases ha with ha|ha
  · have h7 := seven (K:=ResidueField V)
    have hr : π u.r = 4 := by linear_combination ha
    rw [ha,hr] at hb
    rw [ha] at hc
    have hs : π u.s = 1 := by linear_combination hb + 10*h7
    have ht : π u.t = 5 := by linear_combination hc - hs - 4*h7
    exact Extra7.avoid_extra u hz hg' hr hs ht
  · exact avoid u ⟨hz,hg',.inr (ordinary_root _ _ _ hb hc ha)⟩

theorem collision_only (h : Candidate 8 21) :
    ∃ U : ValuationSubring K, CharP (ResidueField U) 7 ∧
      ∃ u : Input U, residue U u.z = 0 ∧
        (residue U u.r = 1 ∨ residue U u.s = 1 ∨ residue U u.t = 1 ∨ residue U u.g = 1) := by
  obtain ⟨U,hU,⟨u⟩⟩ := chart_of_candidate h
  exact ⟨U,hU,u,u.chart.resolve_left u.no_unit⟩

end MF01.Hermite7
