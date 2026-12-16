import NLA.MF01.CrossLiftRepeated

/-! The projected minor is a unit on every cubic square with unit
    cubic constant, and on the c=0, b=6a² line with a nonzero. -/
open Polynomial IsLocalRing
namespace MF01.LastGate.CrossLift
variable {R T : Type*} [CommRing R] [CommRing T]

lemma project_map (f : R →+* T) (B Q : R[X]) (i : Row) :
    f (project B Q i)=project (B.map f) (Q.map f) i := by
  cases i <;> simp only [project,rem8,coeff_sub,coeff_C_mul,coeff_map,map_sub,map_mul,map_ofNat]

lemma project_scale (B Q : R[X]) (x : R) (i : Row) :
    project B (C x*Q) i=x*project B Q i := by
  cases i <;> simp only [project,rem8,coeff_sub,coeff_C_mul] <;> ring

variable {V : ValuationSubring AlgClosureReal} [CharP (ResidueField V) 13]
  {r : LocalData V 13 13} {D : (ResidueField V)[X]}
local notation "π" => residue V

noncomputable def j (r : LocalData V 13 13) (i : Row) := project r.B (r.B^2-r.S) i
noncomputable def e (r : LocalData V 13 13) (i : Row) := project r.B r.E i
noncomputable def minor (r : LocalData V 13 13) :=
  j r .skew*e r .sixth-j r .sixth*e r .skew

def Independent (r : LocalData V 13 13) (D : (ResidueField V)[X]) :=
  transverse D (r.S.map π) (r.B.map π)≠0

namespace Chart
variable (h : Chart r D)
include h

lemma minor_value :
    π (minor r)=(π r.z)^26*transverse D (r.S.map π) (r.B.map π) := by
  have h0 : project (r.B.map π) (D^2) .sixth=1 := by
    rw [project,low_rem h.face.degM.le,h.face.topM]
  simp only [minor,j,e,map_sub,map_mul,project_map,Polynomial.map_sub,
    Polynomial.map_pow,h.face.quotient.2,project_scale,h0,transverse]
  ring

lemma minor_unit (hi : Independent r D) : IsUnit (minor r) := by
  rw [← residue_ne_zero_iff_isUnit,h.minor_value]
  exact mul_ne_zero (pow_ne_zero _ h.unit) hi

lemma independent (hc : D.coeff 0≠0) : Independent r D := h.face.transverse_nonzero hc

lemma independent_six (ha : D.coeff 2≠0) (hc : D.coeff 0=0)
    (hb : D.coeff 1=6*D.coeff 2^2) : Independent r D := by
  have hl : line (D.coeff 2) (D.coeff 1) (D.coeff 0)=0 := by
    rw [line,hc,hb]
    linear_combination (D.coeff 2)^3*(zero13 (F:=ResidueField V))
  have h5 : (5:ResidueField V)≠0 := by
    exact_mod_cast (show ((5:ℕ):ResidueField V)≠0 from fun hz =>
      (by decide : ¬13∣5) ((CharP.cast_eq_zero_iff _ 13 _).mp hz))
  rw [Independent,h.face.transverse_line hl]
  exact mul_ne_zero h5 (pow_ne_zero _ ha)

end Chart
end MF01.LastGate.CrossLift
