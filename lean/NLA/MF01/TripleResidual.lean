import NLA.MF01.TripleProfile

/-! The leading upper coefficients in physical coordinates.
The free unit e is retained throughout. -/
open Polynomial IsLocalRing
namespace MF01.LastGate.ContactLift.Ends.Triple
variable {V : ValuationSubring AlgClosureReal} [CharP (ResidueField V) 13]
variable {c : IntegralUnit V 12 14} {f : Frame c} {g : Block f} {r : Roots g} {z : Chart r}
local notation "π" => residue V

noncomputable def response (z : Chart r) :=
  C (z.e^3)*X^7*(X-1)^5*(X+4)

lemma Layer.response_eq (h : Layer z) (s : V) (hs : f.d=z.t^15*s) :
    (X-1)^10∣C (π s)*r.T.map π-response z := by
  have hh := r.high
  rw [h.value_zero,map_zero,add_zero] at hh
  have he : (X-1:(ResidueField V)[X])^10∣X^13-1 := by
    rw [← frob13];exact pow_dvd_pow _ (by decide)
  have hp : IsCoprime ((X-1:(ResidueField V)[X])^10) (X^12) := coprime01.symm.pow
  apply hp.dvd_of_dvd_mul_left
  have hu := h.upper s hs
  convert dvd_sub (dvd_neg.mpr (dvd_mul_of_dvd_left he (C (π s)*f.A.map π)))
    (dvd_mul_of_dvd_right hh (C (π s))) using 1
  rw [response]
  linear_combination X^13*hu

lemma response_coeff (s : V) (hh : (X-1)^10∣C (π s)*r.T.map π-response z)
    (i : ℕ) (hi : i<5) :
    π (s*atOne r.T (5+i))=z.e^3*(((X:(ResidueField V)[X])+1)^7*(X+5)).coeff i := by
  have hg := X_pow_dvd_iff.mp (Local.shift.mp hh) (5+i) (by omega)
  rw [map_sub,taylor_mul,taylor_C,coeff_sub,sub_eq_zero,coeff_C_mul] at hg
  rw [map_mul,atOne,← coeff_map,map_taylor,map_one,hg]
  have he : taylor 1 (response z)=C (z.e^3)*(X^5*((X+1)^7*(X+5))) := by
    rw [response,taylor_mul,taylor_mul,taylor_mul,taylor_C,taylor_pow,taylor_pow,
      map_sub,taylor_X,taylor_one,map_one,add_sub_cancel_right,map_add,taylor_X,map_one]
    rw [show (4:(ResidueField V)[X])=C 4 by rw [map_ofNat],taylor_C,map_ofNat]
    ring
  rw [he,coeff_C_mul,add_comm 5 i,coeff_X_pow_mul]

structure Terminal (z : Chart r) (h : Layer z) : Prop where
  data : Only (z.P.map π) (z.Q.map π) (h.W.map π) (π h.δ)
  strong : π h.δ≠0
  ratio : f.b∣z.t^10
  delayed : π f.u=0
  leading : ∃ s, f.d=z.t^15*s ∧ π s≠0 ∧
    C (π s)*f.A.map π=C (z.e^3)*X^6*(X-1)^5*(X+4) ∧
    (X-1)^10∣C (π s)*r.T.map π-response z ∧
    ∀ i<5, z.gap.coeff (5+i)=z.t^i*(s*atOne r.T (5+i)) ∧
      π (s*atOne r.T (5+i))=z.e^3*(((X:(ResidueField V)[X])+1)^7*(X+5)).coeff i

theorem Layer.terminal (h : Layer z) : Terminal z h := by
  obtain ⟨s,hs,hs0⟩ := h.exact_d
  have he := h.response_eq s hs
  refine ⟨h.only,h.unit,h.before_ten,h.value_zero,s,hs,hs0,h.upper s hs,he,?_⟩
  intro i hi
  refine ⟨?_,response_coeff s he i hi⟩
  have he' := z.read_gap (5+i)
  rw [hs,show (15:ℕ)=i+(20-(5+i)) by omega,pow_add] at he'
  apply mul_right_cancel₀ (pow_ne_zero (20-(5+i)) z.live)
  linear_combination -he'

def Residual (c : IntegralUnit V 12 14) : Prop :=
  ∃ (f : Frame c) (g : Block f) (r : Roots g) (z : Chart r) (h : Layer z), Terminal z h

theorem narrow (h : Survives c) : Residual c := by
  obtain ⟨f,g,r,z,a,-⟩ := h
  exact ⟨f,g,r,z,a,a.terminal⟩

end MF01.LastGate.ContactLift.Ends.Triple
