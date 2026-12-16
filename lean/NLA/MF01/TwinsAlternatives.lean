import NLA.MF01.TwinsCoupling

/-! Separate the two possible left inputs and the three right profiles.
A visible lower cubic occurs precisely when the left quadratic survives
and the two fifth scales are comparable. -/
open Polynomial IsLocalRing
namespace MF01.LastGate.ContactLift.Ends.Twins
open Zoom
variable {V : ValuationSubring AlgClosureReal} {c : IntegralUnit V 12 14}
local notation "π" => residue V
variable {f : Frame c} {g : Blocks f} {r : Roots g}
variable {z : Chart r} {H j : ResidueField V} {I Z Q : V[X]} {w : V}
variable {s v δ : V} {P U : V[X]} {x y : ResidueField V}
variable {m p q : V}


noncomputable def innerSix (P : V[X]) := ((P.map π)^2).coeff 6

def Alternatives (z : Chart r) (v p q : V) (P U : V[X]) : Prop :=
  (π q=0 ∧ π p=1 ∧ z.leftTwo=0) ∨
  (π q≠0 ∧ π v=0 ∧
    ((π p*z.leftTwo=0 ∧ innerSix P≠0 ∧ innerThree P U=0) ∨
     (π p*z.leftTwo≠0 ∧ innerSix P=0 ∧ innerThree P U≠0)))

lemma Coupling.alternatives (a : Coupling z I s v m p q P U) : Alternatives z v p q P U := by
  have h := a.lower
  by_cases hq : π q=0
  · have hp : π p=1 := by
      rcases a.balance.mark with hp|he
      · rw [hp,map_one]
      exact (one_ne_zero ((map_one π).symm.trans (he ▸ hq : π (1:V)=0))).elim
    rw [hq,zero_mul,hp,one_mul,eq_neg_iff_add_eq_zero,zero_add] at h
    exact .inl ⟨hq,hp,h⟩
  obtain ⟨hv,x₀,y₀,B,j',hs,_,_,hc⟩ := a.cases.resolve_right (fun hn => hq hn.2.2)
  have h6 : innerSix P=B := hs.sixth
  have h3 : innerThree P U=j' := hs.third
  right
  refine ⟨hq,hv,?_⟩
  rw [h6,h3]
  rw [h3] at h
  rcases hc with ⟨hh,hj,_⟩|⟨hj,hh,_⟩
  · refine .inl ⟨?_,hh,hj⟩
    rw [hj,mul_zero,eq_neg_iff_add_eq_zero,zero_add] at h;exact h
  refine .inr ⟨?_,hh,hj⟩
  intro hz
  rw [hz,neg_zero] at h
  exact mul_ne_zero hq hj h

variable [CharP (ResidueField V) 13]

def EvenShapes (z : Chart r) : Prop :=
  (z.leftTwo=0 ∧ ∃ d, d≠0 ∧ Read (z.P.map π) (z.U.map π) (four 0 0 0 d) 0 0 ∧
    ((z.P.map π)^2).coeff 4=8*d^3) ∨
  (z.leftTwo≠0 ∧ ∃ b, b≠0 ∧ Read (z.P.map π) (z.U.map π) (four 0 b 0 (6*b^2)) 0 0 ∧
    ((z.P.map π)^2).coeff 4=11*b^6 ∧ z.leftTwo=6*b^3)

theorem Silent.even_shapes (h : Silent z H j I Z Q w)
    (hH : H=0) (h4 : ((z.P.map π)^2).coeff 4≠0) : EvenShapes z := by
  obtain ⟨_,_,b,d,hd,hb,hr⟩ := h.even_form hH h4
  rcases hb with rfl|rfl
  · obtain ⟨_,_,ha,hj⟩ := hr.even_zero
    exact .inl ⟨hj,d,hd,hr,ha⟩
  obtain ⟨_,_,ha,hj⟩ := hr.even_six
  have hh : b≠0 := fun hz => hd (by rw [hz];ring)
  have h6 : (6:ResidueField V)≠0 :=
    fun hz => hd (by rw [hz,zero_mul])
  exact .inr ⟨hj.trans_ne (mul_ne_zero h6 (pow_ne_zero _ hh)),b,hh,hr,ha,hj⟩

end MF01.LastGate.ContactLift.Ends.Twins
