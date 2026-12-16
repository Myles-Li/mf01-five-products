import NLA.MF01.CrossLiftEven

open Polynomial
namespace MF01.LastGate.CrossLift

variable {F : Type*} [Field F]

structure Base (F : Type*) [Field F] where
  y : F
  f : F
  H : F[X]
  A : F[X]
  M : F[X]
  B : F[X]

structure Move (F : Type*) [Field F] where
  H : F[X]
  y : F
  f : F
  g : F
  A : F[X]
  M : F[X]
  B : F[X]

noncomputable def Base.P (p : Base F) := p.A^2-C p.f*(even p.y*p.M)

noncomputable def Base.variation (p : Base F) (v : Move F) :=
  C 2*(p.A*v.A)-
    (C v.f*(even p.y*p.M)+C p.f*((C v.y*vel p.y)*p.M+even p.y*v.M+C v.g*odd p.y))

noncomputable def Move.output (v : Move F) (p : Base F) :=
  vary p.B.coeff p.M.coeff p.P.coeff v.B.coeff v.M.coeff (p.variation v).coeff

structure Slope (p : Base F) (v : Move F) (n : F) (o : Four F) : Prop where
  degH : v.H.natDegree≤1
  degA : v.A.natDegree≤12
  degB : v.B.natDegree≤7
  high : ∀ i, v.M.coeff i=2*(p.H*v.H).coeff i+2*v.g*(p.H*p.A).coeff (i+13)
  mid : ∀ i, i<13 → 2*(v.H*p.A+p.H*v.A).coeff i=
    v.g*(p.f*(even p.y*p.M).coeff (i+13)-(p.A^2).coeff (i+13))
  root : ∀ i, 7 < i → 2*(p.B*v.B).coeff i=(X^13*v.H+C v.g*p.A).coeff i
  ninth : 2*(p.B*v.B).coeff 7-v.g*p.A.coeff 7=n
  out : v.output p=o

variable {R : Type*} [CommRing R] {ρ : R →+* F} {σ : R →+* R}
    {d : Diff ρ σ} {z g f : R} {H A M B : R[X]}
    {dz dg df : F} {dH dA dM dB : F[X]}

noncomputable def initial (ρ : R →+* F) (z f : R) (H A M B : R[X]) : Base F :=
  ⟨(ρ z)^2,ρ f,H.map ρ,A.map ρ,M.map ρ,B.map ρ⟩

noncomputable def motion (ρ : R →+* F) (z : R) (dz dg df : F) (dH dA dM dB : F[X]) : Move F :=
  ⟨dH,2*ρ z*dz,df,dg,dA,dM,dB⟩

namespace Variation
variable (v : Variation d z g f H A M B dz dg df dH dA dM dB)
  (h : Point ρ z g f H A M B)
include h v

lemma gap_diff :
    d.poly (gap z g f A M)
      ((initial ρ z f H A M B).variation (motion ρ z dz dg df dH dA dM dB)) := by
  have hy : d.has (z^2) (2*ρ z*dz) := by simpa using v.z'.pow 2
  obtain ⟨T,ht⟩ := hy.odd
  have he := v.A'.sq.sub
    (v.f'.C.mul ((hy.even.mul v.M').add (v.g'.C.mul ht)))
  simp only [gap,even_eq,odd_eq]
  simp only [Polynomial.map_add,Polynomial.map_mul,map_C,h.bar,map_zero,zero_mul,add_zero,
    even_map,odd_map,map_pow ρ] at he
  exact he

lemma output_zero :
    (motion ρ z dz dg df dH dA dM dB).output (initial ρ z f H A M B)=⟨0,0,0,0⟩ := by
  have ht := d.terminal h.toThickRows (v.gap_diff h) v.M' v.B'
  rw [gap_map,h.bar,gap,even_eq,map_zero,zero_mul,add_zero] at ht
  exact ht

end Variation
end MF01.LastGate.CrossLift
