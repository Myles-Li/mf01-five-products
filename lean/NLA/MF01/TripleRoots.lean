import NLA.MF01.TripleLocalSquare

/-! Keep both normalizations and both exact square identities for
the same local factor. The lower error uses the earlier scale b,
so all terms containing the ratio d/b disappear in its reduction. -/
open Polynomial IsLocalRing
namespace MF01.LastGate.ContactLift.Ends.Triple
variable {V : ValuationSubring AlgClosureReal} {c : IntegralUnit V 12 14}
local notation "π" => residue V

structure Roots {f : Frame c} (g : Block f) where
  R : V[X]
  U : V[X]
  T : V[X]
  D : V[X]
  K : V[X]
  N : V[X]
  monicR : R.Monic
  monicU : U.Monic
  degR : R.natDegree=10
  degU : U.natDegree=5
  redR : R.map π=(X-1)^10
  redU : U.map π=(X-1)^5
  sqR : R^2-g.Q=C f.d*T
  sqU : U^2-R=C f.b*D
  degT : T.natDegree<10
  degD : D.natDegree<5
  globalR : c.S-X^6*R=C f.d*K
  globalU : c.B-X^3*U=C f.b*N
  high : (X-1)^10∣f.A.map π+C (π f.u)-X^12*T.map π
  low : (X-1)^5∣f.J.map π-X^6*D.map π

variable [CharP (ResidueField V) 13]

theorem roots {f : Frame c} (g : Block f) : Nonempty (Roots g) := by
  have h1 : c.S^2-g.Q*X^12=C f.d*(f.A+C f.u*g.H) := by
    have h := g.eqn
    rw [f.value,map_mul] at h
    linear_combination f.gap+h
  obtain ⟨R,T,K,hr,hR,hr0,hT,ht,hK,hx⟩ := local_square (n:=10) (k:=6)
    (by decide) f.hd g.monic g.image f.half c.prog.degS c.prog.topS h1
  have h2 : (X-1)^10∣f.A.map π+C (π f.u)-X^12*T.map π := by
    rw [Polynomial.map_add,Polynomial.map_mul,Polynomial.map_C] at hx
    have hu := Polynomial.map_dvd π g.right
    rw [Polynomial.map_pow,Polynomial.map_sub,Polynomial.map_X,Polynomial.map_one,
      Polynomial.map_sub,Polynomial.map_one] at hu
    have hv := (pow_dvd_pow _ (by decide : 10≤14)).trans hu
    convert dvd_sub hx (dvd_mul_of_dvd_right hv (C (π f.u))) using 1
    ring
  obtain ⟨k,hk,hk0⟩ := f.ratio
  have h3 : c.B^2-R*X^6=C f.b*(f.J+C k*K) := by
    rw [hk,map_mul] at hK
    linear_combination f.lower+hK
  obtain ⟨U,D,N,hu,hU,hu0,hD,hd,hN,hy⟩ := local_square (n:=5) (k:=3)
    (by decide) f.hb hr hr0 f.octic c.prog.degB c.prog.topB h3
  rw [Polynomial.map_add,Polynomial.map_mul,Polynomial.map_C,hk0,map_zero,zero_mul,add_zero] at hy
  exact ⟨⟨R,U,T,D,K,N,hr,hu,hR,hU,hr0,hu0,hT,hD,ht,hd,hK,hN,h2,hy⟩⟩

end MF01.LastGate.ContactLift.Ends.Triple
