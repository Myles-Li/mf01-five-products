import NLA.MF01.PureInitial7
import NLA.MF01.OrdinaryLift

/-! Compare all four small coordinates to a sixth root of 7.
If it does not dominate then the endpoint distance does. -/
open IsLocalRing
namespace MF01.Whole7.PureChart
open Hermite19 (K)
variable {V : ValuationSubring K} [CharP (ResidueField V) 7]
local notation "π" => residue V

def ZCase (V : ValuationSubring K) : Prop :=
  ∃ z a b c h : V, z≠0 ∧ residue V z=0 ∧ residue V a=3 ∧
    residue V b=0 ∧ residue V c=0 ∧ residue V h=0 ∧ z^6*h=7 ∧
    All (fun f => eval (mulW W z ⟨1,a,b,c,h⟩) f=0)

def SCase (V : ValuationSubring K) : Prop :=
  ∃ s w a b c : V, s^6=7 ∧ s≠0 ∧ w≠0 ∧ residue V s=0 ∧ residue V w=0 ∧
    residue V a=0 ∧ (residue V b=0 ∨ (residue V b)^6=5) ∧ residue V c=0 ∧
    All (fun f => eval (mulW W s ⟨w,a,b,c,1⟩) f=0)

lemma sigma_side {s w a b c : V} (hs : s^6=7) (hw : w≠0)
    (he : All (fun f => eval (mulW W s ⟨w,a,b,c,1⟩) f=0)) : SCase V := by
  have hn : s≠0 := fun hx => by rw [hx] at hs;norm_num at hs
  have h7 := seven_zero (V:=V)
  have hs0 : π s=0 := by
    apply IsReduced.eq_zero
    exact ⟨6,by rw [← map_pow,hs,map_ofNat,h7]⟩
  obtain ⟨ha,hc,hb,h⟩ := initial hs0 hn he
  rw [map_one,mul_one] at h
  have hw0 : π w=0 := by
    rw [h,eq_comm] at ha
    exact (mul_eq_zero.mp ha).resolve_left (by
      exact_mod_cast (show ((3:ℕ):ResidueField V) ≠ 0 from fun h =>
        (by decide : ¬7 ∣ 3) ((CharP.cast_eq_zero_iff _ 7 _).mp h)))
  refine ⟨s,w,a,b,c,hs,hn,hw,hs0,hw0,h,?_,hc,he⟩
  rw [map_one] at hb
  apply (mul_eq_zero.mp hb).imp_right
  intro heq
  linear_combination 2*heq - ((π b)^6+1)*h7

lemma endpoint_side {z a b c h : V} (hn : z≠0) (hz : π z=0) (hh : π h=0)
    (h7 : z^6*h=7) (he : All (fun f => eval (mulW W z ⟨1,a,b,c,h⟩) f=0)) :
    ZCase V := by
  obtain ⟨ha,hc,hb,_⟩ := initial hz hn he
  rw [map_one,mul_one] at ha
  rw [hh,zero_add] at hb
  refine ⟨z,a,b,c,h,hn,hz,ha,?_,hc,hh,h7,he⟩
  by_contra hne
  exact mul_ne_zero hne (mul_ne_zero Sat7.four_ne (pow_ne_zero _ hne)) hb

theorem split (hp : Pure V) : ZCase V ∨ SCase V := by
  obtain ⟨z,a,b,c,hn,hz,ha,hb,hc,h⟩ := hp
  have hf := cleaned h
  obtain ⟨s,hs⟩ := ring_root (7:V) (by decide : 0<6)
  have hs0 : π s=0 := IsReduced.eq_zero _ ⟨6,by rw [← map_pow,hs,map_ofNat,seven_zero]⟩
  obtain ⟨k,hk,hdiv⟩ := Truncated19.choose_common [z,a,b,c,s] (by simp)
  obtain ⟨Z,eZ⟩ := hdiv z (by simp)
  obtain ⟨A,eA⟩ := hdiv a (by simp)
  obtain ⟨B,eB⟩ := hdiv b (by simp)
  obtain ⟨C,eC⟩ := hdiv c (by simp)
  obtain ⟨S,eS⟩ := hdiv s (by simp)
  have kn : k≠0 := fun he => hn (by rw [eZ,he,zero_mul])
  have branch (v x : V) (hv : v=k*x) (hu : π x≠0) : ∃ y : V, k=v*y := by
    obtain ⟨y,hy⟩ := ((residue_ne_zero_iff_isUnit x).mp hu).exists_right_inv
    exact ⟨y,by rw [hv,mul_assoc,hy,mul_one]⟩
  by_cases hs' : π S=0
  · left
    have hk' : π k=0 := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
      rcases hk with h|h|h|h|h <;> rw [h] <;> assumption
    have he : All (fun f => eval (mulW W k ⟨Z,A,B,C,S^6⟩) f=0) := by
      simpa only [mulW,W,pow_one,← eZ,← eA,← eB,← eC,← mul_pow,← eS,hs] using hf
    obtain ⟨hA,hC,hB,_⟩ := initial hk' kn he
    rw [map_pow,hs',zero_pow (by decide : 6≠0),zero_add] at hB
    have hB0 : π B=0 := by
      by_contra he
      exact mul_ne_zero he (mul_ne_zero Sat7.four_ne (pow_ne_zero _ he)) hB
    have hZ : π Z≠0 := by
      intro he
      rw [he,mul_zero] at hA
      have aux (u : V) (hu : π u=0) : k≠k*u := by
        intro hk
        have hu1 := mul_left_cancel₀ kn ((mul_one k).trans hk)
        rw [← hu1,map_one] at hu
        exact one_ne_zero hu
      simp only [List.mem_cons,List.not_mem_nil,or_false,eZ,eA,eB,eC,eS] at hk
      exact hk.elim (aux Z he) (fun h => h.elim (aux A hA) (fun g =>
        g.elim (aux B hB0) (fun j => j.elim (aux C hC) (aux S hs'))))
    obtain ⟨v,hv⟩ := branch z Z eZ hZ
    have h7 : z^6*(v*S)^6=7 := by rw [← mul_pow,← mul_assoc,← hv,← eS,hs]
    refine endpoint_side (a:=v*A) (b:=v*B) (c:=v*C) hn hz
      (by rw [map_pow,map_mul,hs',mul_zero,zero_pow (by decide : 6≠0)]) h7 ?_
    simpa only [mulW,W,pow_one,mul_one,h7,← mul_assoc,← hv,← eA,← eB,← eC] using hf
  · right
    obtain ⟨v,hv⟩ := branch s S eS hs'
    have hw : v*Z≠0 := by
      intro he
      exact hn (by rw [eZ,hv,mul_assoc,he,mul_zero])
    refine sigma_side (a:=v*A) (b:=v*B) (c:=v*C) hs hw ?_
    simpa only [mulW,W,pow_one,mul_one,hs,← mul_assoc,← hv,← eZ,← eA,← eB,← eC] using hf

end MF01.Whole7.PureChart
