import NLA.MF01.TwinsClash

/-! Both sixth entries are already determined. The only additional
hypotheses for the contradiction are two scalar first corrections. -/
open Polynomial IsLocalRing
namespace MF01.LastGate.ContactLift.Ends.Twins
open Zoom
variable {V : ValuationSubring AlgClosureReal} {c : IntegralUnit V 12 14}
local notation "π" => residue V
variable {f : Frame c} {g : Blocks f} {r : Roots g}
variable {z : Chart r} {H j : ResidueField V} {I Z Q : V[X]} {w : V}
variable {x : ResidueField V} {L : V[X]}


variable [CharP (ResidueField V) 13]

lemma Single.mid_six (a : Single z j I w x L) (h : Ramified z H j I Z Q w) :
    π (project c.B Z .sixth)=5*x^13 := by
  obtain ⟨he,_,_⟩ := border_rows f.octic h.full.image (natDegree_map_le.trans h.full.degree)
    h.full.row
  rw [Quarter.project_map,he,a.value,a.leftThird]
  linear_combination -3*x^13*(Outer.thirteen (R:=ResidueField V))

lemma Single.square_six (a : Single z j I w x L) :
    π (project c.B (L^2) .sixth)=11*x^24 := by
  let k := 4*x^12
  let y := ((z.P.map π)^2).coeff 4
  have hl : L.map π=C k*quadBase (-1) 0^2+C (4*k)*quadBase (-1) 0+C (-y)*X+C y := by
    rw [a.data.leading]
    unfold k y quadBase;simp only [map_zero,map_neg,map_mul,map_one,map_ofNat];ring
  have hb : (c.B.map π).coeff 7=4*(-1) := by rw [octic7 f.octic];ring
  have hd : c.B.map π=quadBase (-1) 0^4 := by
    rw [f.octic,quadBase,map_zero,map_neg,map_one];ring
  have ht : (c.B.map π).coeff 8=1 := by rw [coeff_map,c.prog.topB,map_one]
  have h6 := (base_rows hb hl).1
  rw [← hd] at h6
  have hm : project (c.B.map π) ((L.map π)^2) .sixth=2*k*(4*k) := by
    rw [← h6]
    simp only [project,rem8,coeff_sub,coeff_C_mul,ht];ring
  rw [Quarter.project_map,Polynomial.map_pow,hm]
  unfold k;linear_combination 9*x^24*(Outer.thirteen (R:=ResidueField V))

def NextEntry (t : V) (A : Row → V) (d : ResidueField V) : Prop :=
  ∃ r, testRow A=t*r ∧ π r=d

theorem Single.incompatible (a : Single z j I w x L) (h : Ramified z H j I Z Q w)
    (hj : j≠0) (h4 : ((z.P.map π)^2).coeff 4≠0) :
    ¬(NextEntry z.t (project c.B Z) (x^14) ∧
      NextEntry z.t (project c.B (L^2)) (12*x^25)) := by
  rintro ⟨he,hq⟩
  exact a.avoid h hj h4 ⟨a.mid_six h,he⟩ ⟨a.square_six,hq⟩

end MF01.LastGate.ContactLift.Ends.Twins
