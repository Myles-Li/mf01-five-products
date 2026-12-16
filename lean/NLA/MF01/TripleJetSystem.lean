import NLA.MF01.TripleJetHigh
import NLA.MF01.TripleJetLower

/-! Initial equations of the weighted system, including the actual
unscaled fourth coefficient restriction. -/
open Polynomial IsLocalRing
namespace MF01.LastGate.ContactLift.Ends.Triple

structure Jet.System {F : Type*} [Field F] (x : Jet F) : Prop where
  live : x.e≠0
  sixth : x.lead6=10*x.l*x.e^3
  seventh : x.lead7=8*x.l^2*x.e^3
  eighth : x.lead8=x.l^3*x.e^3
  ninth : x.lead9=2*x.l^4*x.e^3
  tenth : x.lead10=0
  eleventh : x.lead11=0
  twelfth : x.lead12=0
  last : x.lead13=0
  fourth : x.k+3*x.l*x.j+3*x.l^2*x.w+6*x.l^3*x.d*x.e=0

lemma response_small {F : Type*} [Field F] [CharP F 13] (i : ℕ) (hi : i<4) :
    (((X:F[X])+1)^7*(X+5)).coeff (i+1)=(![10,8,1,2] : Fin 4 → F) ⟨i,hi⟩ := by
  rw [mul_add,coeff_add,coeff_mul_X,
    show (5:F[X])=C 5 by rw [map_ofNat],coeff_mul_C,
    show (X+1:F[X])=X+C 1 by rw [map_one],coeff_X_add_C_pow,coeff_X_add_C_pow]
  have he := Outer.thirteen (R:=F)
  interval_cases i
  · change _ = 10
    norm_num [Nat.choose]
    linear_combination 2*he
  · change _ = 8
    norm_num [Nat.choose]
    linear_combination 8*he
  · change _ = 1
    norm_num [Nat.choose]
    linear_combination 15*he
  · change _ = 2
    norm_num [Nat.choose]
    linear_combination 16*he

variable {V : ValuationSubring AlgClosureReal} {c : IntegralUnit V 12 14}
variable {f : Frame c} {g : Block f} {r : Roots g} {z : Chart r} {h : Layer z}
local notation "π" => residue V


namespace Placed
variable {x : Jet V} {s : V} (m : Placed z x s)
include m

lemma scaled {a : V} {i : ℕ} (hi : i<4) (hh : Terminal z h)
    (he : x.g s (5+(i+1))=s^(3*(i+1))*a) [CharP (ResidueField V) 13] :
    π a=(π x.l)^(i+1)*z.e^3*((![10,8,1,2] : Fin 4 → ResidueField V) ⟨i,hi⟩) := by
  obtain ⟨r',_,_,_,_,ht⟩ := hh.leading
  obtain ⟨hf,hg⟩ := ht (i+1) (by omega)
  rw [m.gap _ (by omega),he,m.t,mul_pow,← pow_mul,mul_assoc] at hf
  have hv := congrArg π (mul_left_cancel₀ (pow_ne_zero _ m.nz) hf)
  rw [map_mul,map_pow,hg,response_small i hi,← mul_assoc] at hv
  exact hv

lemma vanished {a : V} {i n : ℕ} (hi : i<14) (hl : 10 ≤ i)
    (he : x.g s i=s^n*a) : π a=0 := by
  rw [m.high i hi hl] at he
  rw [(mul_eq_zero.mp he.symm).resolve_left (pow_ne_zero _ m.nz),map_zero]

theorem system [CharP (ResidueField V) 13] (hh : Terminal z h) : (x.change π).System := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,m.fourth_eq⟩
  · change π x.e≠0;rw [m.E];exact hh.data.nonzero
  · have he := m.scaled (i:=0) (by decide) hh (x.row6 s)
    rw [Jet.red6 _ _ m.small,← m.E] at he
    change (x.change π).lead6=(π x.l)^(0+1)*(π x.e)^3*10 at he
    rw [he];simp only [Jet.change];ring
  · have he := m.scaled (i:=1) (by decide) hh (x.row7 s)
    rw [Jet.red7 _ _ m.small,← m.E] at he
    change (x.change π).lead7=(π x.l)^(1+1)*(π x.e)^3*8 at he
    rw [he];simp only [Jet.change];ring
  · have he := m.scaled (i:=2) (by decide) hh (x.row8 s)
    rw [Jet.red8 _ _ m.small,← m.E] at he
    change (x.change π).lead8=(π x.l)^(2+1)*(π x.e)^3*1 at he
    rw [he];simp only [Jet.change];ring
  · have he := m.scaled (i:=3) (by decide) hh (x.row9 s)
    rw [Jet.red9 _ _ m.small,← m.E] at he
    change (x.change π).lead9=(π x.l)^(3+1)*(π x.e)^3*2 at he
    rw [he];simp only [Jet.change];ring
  · rw [← Jet.red10 _ _ m.small]
    exact m.vanished (by decide) (by decide) (x.row10 s)
  · rw [← Jet.red11 _ _ m.small]
    exact m.vanished (by decide) (by decide) (x.row11 s)
  · rw [← Jet.red12 _ _ m.small]
    exact m.vanished (by decide) (by decide) (x.row12 s)
  · rw [← Jet.red13 _ _ m.small]
    exact m.vanished (by decide) (by decide) (x.row13 s)

end Placed
end MF01.LastGate.ContactLift.Ends.Triple
