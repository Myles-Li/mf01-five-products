import NLA.MF01.CrossLiftRight0
import NLA.MF01.CrossLiftRight1
import NLA.MF01.CrossLiftRight2
import NLA.MF01.CrossLiftRight3
import NLA.MF01.CrossLiftRight4

/-! The nonzero-constant chart is impossible, even without a fourteenth
    contact. The five right inverse columns cover every root of the gate. -/
open Polynomial IsLocalRing
namespace MF01.LastGate.CrossLift
namespace Cert
open Digits13.Form
variable {F : Type*} [Field F] [CharP F 13] {r : F}

theorem rank (hr : ev r 0 0 Simple.gate=0) : Rank (model r) := by
  intro i
  have row {n i j l k : ℕ} {a : Fin 5} (s : Column)
      (hv : s.Verify n i j l k)
      (he : rows5 (n:F) ⟨i,j,l,k⟩=Pi.single a 1) :
      ∃ u, Rel (model r) u (Pi.single a 1) := by
    rw [← he]
    exact s.verified hr hv
  fin_cases i
  · apply row Col0.c Col0.verified
    funext i
    fin_cases i <;> simp [rows5]
  · apply row Col1.c Col1.verified
    funext i
    fin_cases i <;> simp [rows5]
  · apply row Col2.c Col2.verified
    funext i
    fin_cases i <;> simp [rows5]
  · apply row Col3.c Col3.verified
    funext i
    fin_cases i <;> simp [rows5]
  apply row Col4.c Col4.verified
  funext i
  fin_cases i <;> simp [rows5]

end Cert

theorem Point.exclude {F R : Type*} [Field F] [CharP F 13] [CommRing R] [CharP R 13]
    {ρ : R →+* F} {z g f : R} {H A M B : R[X]} (h : Point ρ z g f H A M B)
    (hc : Chain ρ) : False := by
  apply h.impossible hc
  rw [Cert.matches_initial h rfl]
  exact Cert.rank (Cert.gate_zero h.tests)

variable {V : ValuationSubring AlgClosureReal} [CharP (ResidueField V) 13]
  {r : LocalData V 13 13} {D : (ResidueField V)[X]}

theorem Chart.constant_zero (h : Chart r D) : D.coeff 0=0 := by
  by_contra hc
  obtain ⟨_,_,_,_,_,_,_,hp⟩ := h.point hc
  let : CharP (Thick V) 13 := Thick.char V
  exact hp.exclude (thick_chain V)

theorem Chart.axes (h : Chart r D) :
    D.coeff 0=0 ∧ (D.coeff 2=0 ∨ D.coeff 1=0 ∨
      D.coeff 1=6*D.coeff 2^2 ∨ D.coeff 1= -3*D.coeff 2^2) := by
  refine ⟨h.constant_zero,?_⟩
  by_cases ha : D.coeff 2=0
  · exact .inl ha
  by_cases hb : D.coeff 1=0
  · exact .inr (.inl hb)
  have he := h.face.factors
  rw [h.constant_zero] at he
  exact .inr (.inr (two_axes ha hb he))

end MF01.LastGate.CrossLift
