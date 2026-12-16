import NLA.MF01.TwinsPureDirection

/-! Both outside columns in one common normalization. The right-hand
inner profile is high whenever the cubic scale is strict. -/
open Polynomial IsLocalRing
namespace MF01.LastGate.ContactLift.Ends.Twins
open Zoom
variable {V : ValuationSubring AlgClosureReal} {c : IntegralUnit V 12 14}
local notation "π" => residue V
variable {f : Frame c} {g : Blocks f} {r : Roots g}
variable {z : Chart r} {H j : ResidueField V} {I Z Q : V[X]} {w : V}
variable {b : ResidueField V}
variable {s v m p q : V} {P U : V[X]} {d : ResidueField V}

variable [CharP (ResidueField V) 13]

lemma PureInput.inner_high (a : PureInput z d) (n : Rezoom z I s v m p q P U) (hv : π v=0) :
    innerSix P≠0 ∧ ∃ x y, Read (P.map π) (U.map π) (two x y) (innerSix P) 0 ∧
      y≠0 ∧ (x=0 ∨ y=6*x^2) := by
  have hz := (a.direction n).2.2
  obtain ⟨x,y,h,j,hS,hr,hf,hc⟩ := n.types (by rw [n.value,hv];ring)
  have he : innerSix P=h := hS.sixth
  have hj : j=0 := hS.third.symm.trans hz
  obtain ⟨hh,_,hy,hx⟩ := hc.resolve_right (fun he => he.1 hj)
  rw [hj] at hr
  rw [he]
  exact ⟨hh,x,y,hr,hy,hx⟩

structure OuterPair (z : Chart r) (I Q : V[X]) (s v m p q : V) (P U : V[X])
    (d : ResidueField V) : Prop where
  input : PureInput z d
  narrow : NarrowEven z I s v m p q P U
  first : ∃ D : V[X], z.J=C (z.t*s^6)*D ∧ D.map π=pureDir ((π v)^2*d^2) (innerTwo P U)
  cubic : AtOrder (z.t*s) ((U^2-P).coeff 3) (3*((π v)^2*d^2)-4*innerTwo P U)
  zero : innerThree P U=0
  high : π v=0 → innerSix P≠0 ∧ ∃ x y, Read (P.map π) (U.map π) (two x y) (innerSix P) 0 ∧
      y≠0 ∧ (x=0 ∨ y=6*x^2)
  last : ∃ R : V[X], Q=C (z.t*(s^3*m)^2)*R ∧
    R.map π=(C (2*((π q)^2*innerSix P-(π p)^2*(8*d^3))*(8*d^3))*X^2+
      C ((π p)^2*(8*d^3)^2))*(X-1)^4

theorem PureEven.columns (h : PureEven z H j I Z Q w) (hH : H=0)
    (h4 : ((z.P.map π)^2).coeff 4≠0) :
    ∃ s v m p q P U d, OuterPair z I Q s v m p q P U d := by
  obtain ⟨_,d,hd,hr,hA⟩ := h.pure hH h4
  obtain ⟨s,v,m,p,q,P,U,n⟩ := h.inner hH h4
  have a : PureInput z d := ⟨h.at_scale hH h4,hd,hr⟩
  obtain ⟨hJ,hc,hz⟩ := a.direction n.toRezoom
  refine ⟨s,v,m,p,q,P,U,d,a,n,hJ,hc,hz,a.inner_high n.toRezoom,?_⟩
  obtain ⟨k,hk,hk'⟩ := n.data.top
  have ht : z.t^2=(s^3*m)^2*p^2 := by rw [n.balance.fifth.1,mul_pow]
  obtain ⟨R,hR,hR'⟩ := h.square_at hH h4 hk ht
  rw [hk',hA,map_pow] at hR'
  exact ⟨R,hR,hR'⟩

def ColumnPairs (c : IntegralUnit V 12 14) : Prop :=
  ∃ (f : Frame c) (g : Blocks f) (r : Roots g) (z : Chart r)
    (H j : ResidueField V) (I Z Q : V[X]) (w : V), PureEven z H j I Z Q w ∧
     (H=0 → ((z.P.map π)^2).coeff 4≠0 → ∃ s v m p q P U d, OuterPair z I Q s v m p q P U d)

theorem column_pairs (h : RecoveredPairs c) : ColumnPairs c := by
  obtain ⟨f,g,r,z,H,j,I,Z,Q,w,hh⟩ := pure_even_pairs h
  exact ⟨f,g,r,z,H,j,I,Z,Q,w,hh,hh.columns⟩

end MF01.LastGate.ContactLift.Ends.Twins
