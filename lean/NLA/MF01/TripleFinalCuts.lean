import NLA.MF01.TripleJetResult

/-! Both endpoint conditions use the same complete remainder.
Reduce modulo the actual monic quintic before specializing it. -/
open Polynomial IsLocalRing
namespace MF01.LastGate.ContactLift.Ends.Triple
variable {V : ValuationSubring AlgClosureReal} {c : IntegralUnit V 12 14}
variable {f : Frame c} {g : Block f} {r : Roots g} {z : Chart r}
local notation "π" => residue V

variable {n v : V} {K : V[X]}

namespace Record
variable (h : Record z n v K)
include h

lemma cuts : ∃ M N : V[X], X^3∣C v*f.F-C (z.t^10)*M ∧
    r.U∣C v*f.F+C (v*f.u)*g.H-C (z.t^5)*X^12*K-C (z.t^10)*N := by
  let M := C v*(C (z.t^5*v)*r.K^2-C n*r.N*f.I)
  have he : C v*(C f.d*r.K^2-C f.b*r.N*f.I)=C (z.t^10)*M := by
    rw [h.upper,h.lower];unfold M;simp only [map_mul,map_pow];ring
  refine ⟨M,M-C v*2*X^6*C n*r.D*r.K,?_,?_⟩
  · rw [← he,← mul_sub]
    exact dvd_mul_of_dvd_right r.left _
  have h1 := dvd_mul_of_dvd_right h.remainder (X^12)
  have h2 : r.U∣C v*2*X^6*r.U^2*r.K :=
    dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_pow_self r.U (by decide : 2≠0)) _) _
  have h3 : r.U∣C v*X^3*r.U*f.I :=
    dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  have hu := r.sqU
  rw [h.lower,map_mul] at hu
  rw [r.full,map_mul]
  convert dvd_sub (dvd_add h1 h2) h3 using 1
  linear_combination he-C v*2*X^6*r.K*hu

lemma normalize {p a w : V} {Z : V[X]} (hp : p≠0)
    (ht : z.t^5=p*a) (hu : v*f.u=p*w) (hz : C v*f.F=C p*Z) :
    X^3∣Z.map π ∧ (X-1)^5∣Z.map π+C (π w)-C (π a*z.e^4)*X^12*patternK (ResidueField V) := by
  obtain ⟨M,N,hx,hy⟩ := h.cuts
  have ht' : z.t^10=p*(a*z.t^5) := by rw [← mul_assoc,← ht,← pow_add]
  rw [hz,ht',map_mul,mul_assoc,← mul_sub] at hx
  have he : C v*f.F+C (v*f.u)*g.H-C (z.t^5)*X^12*K-C (z.t^10)*N =
      C p*(Z+C w*g.H-C a*X^12*K-C (a*z.t^5)*N) := by
    rw [hz,hu,ht',ht];simp only [map_mul];ring
  rw [he] at hy
  have h1 := Polynomial.map_dvd π (cancel_scalar hp (monic_X.pow 3) hx)
  have h2 := Polynomial.map_dvd π (cancel_scalar hp r.monicU hy)
  simp only [Polynomial.map_pow,Polynomial.map_X,Polynomial.map_sub,Polynomial.map_add,
    Polynomial.map_mul,Polynomial.map_C,map_mul,map_pow,z.small,zero_pow (by decide : (5:ℕ)≠0),
    mul_zero,map_zero,zero_mul,sub_zero,r.redU,h.image] at h1 h2
  have h3 := Polynomial.map_dvd π g.right
  rw [Polynomial.map_pow,Polynomial.map_sub,Polynomial.map_X,Polynomial.map_one,
    Polynomial.map_sub,Polynomial.map_one] at h3
  refine ⟨h1,?_⟩
  rw [map_mul,map_pow]
  convert dvd_sub h2 (dvd_mul_of_dvd_right
    ((pow_dvd_pow _ (by decide : 5≤14)).trans h3) (C (π w))) using 1
  ring

end Record
end MF01.LastGate.ContactLift.Ends.Triple
