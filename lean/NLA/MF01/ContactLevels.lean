import NLA.MF01.ContactBoth

/-! The remaining simple-simple pair has one of three first
directions. The scale, before reduction, is retained. -/
open Polynomial IsLocalRing
namespace MF01.LastGate.ContactLift
namespace Pair
variable {F : Type*} [Field F] [CharP F 13] {t u : F} {A : F[X]}
noncomputable def base (t : F) : F[X] := X*(X-1)^3*(X-C (t+1))^2

structure Levels (A : F[X]) (u t : F) : Prop where
  left : ∃ x, X^5∣A-C x*base t
  right : ∃ y, (X-1)^6∣A+C u-C y*base t
  option : X^5∣A ∨ (X-1)^6∣A+C u ∨ ∃ y, (X-1)^7∣A+C u-C y*base t

local instance : Fact (Nat.Prime 13) := ⟨by decide⟩

lemma left_change {x : F}
    (h : X^5∣A-C x*X^1*((X-1)^8*(X-C (t+1)))^2) :
    X^5∣A-C (-x)*base t := by
  have he : C x*X^1*((X-1)^8*(X-C (t+1)))^2=C x*base t*(X^13-1) := by
    have h13 : (X-1:F[X])^13=X^13-1 := by rw [sub_pow_char (p:=13),one_pow]
    rw [base,← h13]
    ring
  rw [he] at h
  rw [map_neg]
  convert dvd_add h (dvd_mul_of_dvd_right (pow_dvd_pow (X:F[X]) (by decide : 5≤13))
    (C x*base t)) using 1
  ring

lemma right_change {y : F} {i : ℕ} (hi : i≤13)
    (h : (X-1)^i∣A+C u-C y*(X-1)^3*(X^7*(X-C (t+1)))^2) :
    (X-1)^i∣A+C u-C y*base t := by
  have he : C y*(X-1)^3*(X^7*(X-C (t+1)))^2=C y*base t*((X-1)^13+1) := by
    rw [sub_pow_char (p:=13),one_pow,sub_add_cancel,base]
    ring
  rw [he] at h
  convert dvd_add h (dvd_mul_of_dvd_right (pow_dvd_pow (X-1:F[X]) hi) (C y*base t)) using 1
  ring

variable {V : ValuationSubring AlgClosureReal} [CharP (ResidueField V) 13]
local notation "π" => residue V

theorem levels (c : IntegralUnit V 12 14) {t : ResidueField V}
    {D : (ResidueField V)[X]} (he : c.reduce.S=T (ResidueField V)*D)
    (hs : c.reduce.S^2=c.reduce.P)
    (hd : D=X*(X-1)*(X-C (t+1))) (ht : t^2-2*t+7=0) :
    ∃ (d u : V) (A : V[X]), d≠0 ∧ π d=0 ∧ c.θ=d*u ∧ c.S^2-c.P=C d*A ∧
      Active c.reduce.S c.reduce.B D (A.map π) (π u) ∧
      Levels (A.map π) (π u) t := by
  obtain ⟨d,u,A,hn,hθ,hg,h⟩ := jet c
  have hnc := h.nonconstant c.reduce.prog.degS c.reduce.prog.topS he
  have hA : A.map π≠0 := by simpa using hnc 0
  have hz : π d=0 := by
    have hm := congrArg (Polynomial.map π) hg
    change (c.S.map π)^2=c.P.map π at hs
    rw [Polynomial.map_sub,Polynomial.map_pow,hs,sub_self,Polynomial.map_mul,
      Polynomial.map_C] at hm
    exact C_eq_zero.mp ((mul_eq_zero.mp hm.symm).resolve_right hA)
  have ha : Active c.reduce.S c.reduce.B D (A.map π) (π u) :=
    ⟨h,hnc,fun h => (h (by rw [hd];exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _)).elim,
      fun h => (h (by rw [hd];exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _)).elim⟩
  refine ⟨d,u,A,hn,hz,hθ,hg,ha,?_⟩
  obtain ⟨ht0,ht1⟩ := quadratic_units ht
  have hl : c.reduce.S=X^7*((X-1)^8*(X-C (t+1))) := by rw [he,T,hd];ring
  have hr : c.reduce.S=(X-1)^8*(X^7*(X-C (t+1))) := by rw [he,T,hd];ring
  obtain ⟨⟨x,hx⟩,⟨y,hy⟩,ho⟩ := Local.both c hn hz hθ hg h hl hr
    (by simp;intro hh;apply ht1;linear_combination -hh) (by simp [ht0])
  refine ⟨⟨-x,left_change hx⟩,⟨y,right_change (by decide) hy⟩,?_⟩
  rcases ho with h0|h1|⟨z,hz⟩
  · exact .inl h0
  · exact .inr (.inl h1)
  exact .inr (.inr ⟨z,right_change (by decide) hz⟩)

end Pair
end MF01.LastGate.ContactLift
