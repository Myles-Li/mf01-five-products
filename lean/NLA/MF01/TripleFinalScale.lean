import NLA.MF01.TripleInterpolate

/-! Nonvanishing at the final scale follows from interpolation.
No division by the unknown middle projection. -/
open Polynomial IsLocalRing
namespace MF01.LastGate.ContactLift.Ends.Triple
variable {V : ValuationSubring AlgClosureReal} {c : IntegralUnit V 12 14}
variable {f : Frame c} {g : Block f} {r : Roots g} {z : Chart r}
local notation "π" => residue V

variable {n v : V} {K : V[X]} [CharP (ResidueField V) 13]

theorem Record.finish (h : Record z n v K) :
    π f.u=0 ∧ ∃ (p : V) (d : ResidueField V) (Z : V[X]), p≠0 ∧ d≠0 ∧
      C v*f.F=C p*Z ∧ Z.map π=C d*patternF (ResidueField V) := by
  obtain ⟨p,a,w,b₁,b₂,b₃,Z,hp,ht,hu,h1,h2,h3,hZ,hn⟩ :=
    Pair.next_scale (C v*f.F) (v*f.u) 0 0 0 (pow_ne_zero 5 z.live)
  obtain ⟨hx,hy⟩ := h.normalize hp ht hu hZ
  have hd : (C v*f.F).natDegree≤6 := (natDegree_C_mul_le _ _).trans f.degreeF
  rw [hZ,natDegree_C_mul hp] at hd
  obtain ⟨hz,hw⟩ := interpolate (natDegree_map_le.trans hd) hx hy
  have kill (x : V) (he : (0:V)=p*x) : π x=0 :=
    by rw [(mul_eq_zero.mp he.symm).resolve_left hp,map_zero]
  have ha : π a≠0 := by
    intro he
    simp [kill _ h1,kill _ h2,kill _ h3,hz,hw,he] at hn
  have hs : π p=0 := by
    have he := congrArg π ht
    rw [map_pow,z.small,zero_pow (by decide : (5:ℕ)≠0),map_mul] at he
    exact (mul_eq_zero.mp he.symm).resolve_right ha
  have h0 : π f.u=0 := by
    have he := congrArg π hu
    rw [map_mul,map_mul,hs,zero_mul] at he
    exact (mul_eq_zero.mp he).resolve_left h.upper_unit
  exact ⟨h0,p,π a*z.e^4,Z,hp,mul_ne_zero ha (pow_ne_zero 4 h.nonzero),hZ,hz⟩

end MF01.LastGate.ContactLift.Ends.Triple
