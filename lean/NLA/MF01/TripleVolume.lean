import NLA.MF01.TripleFinalScale

/-! Cancel the three common column factors in the original domain,
then specialize. -/
open Polynomial IsLocalRing
namespace MF01.LastGate.ContactLift.Ends.Triple
open Quarter

section
variable {R S : Type*} [CommRing R] [CommRing S]

noncomputable def volume (B J E Q : R[X]) :=
  let a (i : Row) : Quad R := ⟨project B J i,project B E i,project B Q i⟩
  det3 (a .sixth) (a .fifth) (a .skew)

lemma volume_scale (B J E Q : R[X]) (a b c : R) :
    volume B (C a*J) (C b*E) (C c*Q)=a*b*c*volume B J E Q := by
  simp only [volume,det3,project_scale];ring

lemma volume_middle (B J E Q : R[X]) (b : R) :
    volume B J (C b*E) Q=b*volume B J E Q := by
  simp only [volume,det3,project_scale];ring

lemma volume_map (B J E Q : R[X]) (m : R →+* S) :
    m (volume B J E Q)=volume (B.map m) (J.map m) (E.map m) (Q.map m) := by
  simp only [volume,det3,map_add,map_sub,map_mul,project_map]

end

variable {V : ValuationSubring AlgClosureReal} {c : IntegralUnit V 12 14}
variable {f : Frame c} {g : Block f} {r : Roots g} {z : Chart r}
local notation "π" => residue V


lemma Frame.zero (f : Frame c) : volume c.B f.J f.F (f.L^2)=0 := by
  have h : volume c.B (c.B^2-c.S) c.E (c.L^2)=0 := (necessary c.prog.full).1
  rw [f.lower,f.qe,f.ql,mul_pow,← map_pow,volume_scale] at h
  have he := (mul_eq_zero.mp h).resolve_left
    (mul_ne_zero (mul_ne_zero f.hb f.hd) (pow_ne_zero 2 f.hd))
  simpa only [volume,det3,f.projectF] using he

lemma Frame.specialize (f : Frame c) {p v : V} {Z : V[X]}
    (hp : p≠0) (hz : C v*f.F=C p*Z) (n : V) :
    volume (c.B.map π) (C (π n)*f.J.map π) (Z.map π) ((f.L.map π)^2)=0 := by
  have he : volume c.B f.J Z (f.L^2)=0 := by
    apply mul_left_cancel₀ hp
    rw [← volume_middle,← hz,volume_middle,f.zero,mul_zero,mul_zero]
  have hh : volume c.B (C n*f.J) Z (f.L^2)=0 := by
    have ht := volume_scale c.B f.J Z (f.L^2) n 1 1
    rw [he,mul_zero,map_one,one_mul,one_mul] at ht
    exact ht
  have hh' := congrArg π hh
  rwa [volume_map,Polynomial.map_mul,Polynomial.map_C,Polynomial.map_pow,map_zero] at hh'

end MF01.LastGate.ContactLift.Ends.Triple
