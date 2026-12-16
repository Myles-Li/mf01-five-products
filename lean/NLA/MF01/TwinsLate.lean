import NLA.MF01.TwinsFourth
import NLA.MF01.TwinsCubicForm
import NLA.MF01.TwinsSquare
import NLA.MF01.TwinsLive

/-! All normalized left input families when the upper coefficient
is zero. The value i is the signed third coefficient on that side. -/
open Polynomial IsLocalRing
namespace MF01.LastGate.ContactLift.Ends.Twins
variable {F : Type*} [Field F] [CharP F 13] {a b c d i : F} {P U : F[X]}

def FourthCases (a b c d i : F) : Prop :=
  a=0 ∧ d≠0 ∧
    ((c=0 ∧ i=0 ∧ (b=0 ∨ d=6*b^2)) ∨
     (b≠0 ∧ c≠0 ∧ d=4*b^2 ∧ c^2=11*b^3 ∧ i=2*b*c ∧ i≠0))

def LaterCases (a b c d i : F) : Prop :=
  (d=0 ∧ ∃ u v, four a b c d=(1+C u*X)^2*(1+C v*X) ∧ i=3*(v-u)^5) ∨
  (d≠0 ∧ ∃ u v, four a b c d=(two u v)^2 ∧ i= -2*u*(v-6*u^2)*(v+3*u^2))

structure Profile (P U : F[X]) (i : F) : Prop where
  exactForm : ∃ a b c d, Read P U (four a b c d) 0 i ∧ Flat a b c d ∧
    (P^2).coeff 4= -2*(four a b c d^7).coeff 12 ∧
    (((P^2).coeff 4≠0 ∧ FourthCases a b c d i) ∨
     ((P^2).coeff 4=0 ∧ LaterCases a b c d i))

theorem Flat.later (h : Flat a b c d) (hr : Read P U (four a b c d) 0 i)
    (ht : (four a b c d^7).coeff 12=0) : LaterCases a b c d i := by
  by_cases hd : d=0
  · subst d;exact .inl ⟨rfl,h.third hr⟩
  obtain ⟨u,v,he⟩ := h.square hd ht
  exact .inr ⟨hd,u,v,he,by rw [hr.low,he,square_value]⟩

theorem profile (hs : Side 12 P U 0 i) (h : Flat a b c d)
    (hr : Read P U (four a b c d) 0 i) : Profile P U i := by
  have he := h.fourth hs hr
  refine ⟨⟨a,b,c,d,hr,h,he,?_⟩⟩
  by_cases ht : (four a b c d^7).coeff 12=0
  · exact .inr ⟨by rw [he,ht,mul_zero],h.later hr ht⟩
  exact .inl ⟨he.trans_ne (mul_ne_zero (neg_ne_zero.mpr two_unit13) ht),h.central hr ht⟩

variable {V : ValuationSubring AlgClosureReal} {c : IntegralUnit V 12 14}
local notation "π" => residue V
variable {f : Frame c} {g : Blocks f} {r : Roots g}

variable [CharP (ResidueField V) 13] {z : Chart r} {H j : ResidueField V}

structure Late (z : Chart r) (H j : ResidueField V) : Prop extends Balance z H j where
  cases : H=0 → ((z.Q.map π)^2).coeff 4=0 ∧ Profile (z.P.map π) (z.U.map π) (-j)

theorem Balance.late (h : Balance z H j) : Late z H j := by
  refine ⟨h,?_⟩
  intro he
  subst H
  obtain ⟨a,b,c,d,hr,h11⟩ := h.constraint
  exact ⟨h.right.right_fourth,profile h.left (hr.flat h11) hr⟩

def LatePair (c : IntegralUnit V 12 14) : Prop :=
  ∃ (f : Frame c) (g : Blocks f) (r : Roots g) (z : Chart r) (H j : ResidueField V), Late z H j

theorem restrict_late (h : BalancedPair c) : LatePair c := by
  obtain ⟨f,g,r,z,H,j,hh⟩ := h
  exact ⟨f,g,r,z,H,j,hh.late⟩

end MF01.LastGate.ContactLift.Ends.Twins
