import NLA.MF01.TripleDerivative

/-! Compare the two adjacent powers t^15 and t^16 of the local
parameter, retaining any common cancellation in the square error. -/
open Polynomial IsLocalRing
namespace MF01.LastGate.ContactLift.Ends.Triple
variable {V : ValuationSubring AlgClosureReal} {c : IntegralUnit V 12 14}
variable {f : Frame c} {g : Block f} {r : Roots g} {z : Chart r}
local notation "π" => residue V

structure Layer (z : Chart r) where
  δ : V
  q : V
  l : V
  W : V[X]
  unitW : W.map π≠0
  factor : z.gap=C δ*W
  nonzero : δ≠0
  atLeast : 4≤(W.map π).natDegree
  first : f.d=δ*z.t^15*l
  next : δ*z.t^16=f.d*q
  ratio : z.t=l*q

theorem layer [CharP (ResidueField V) 13] (z : Chart r) : Nonempty (Layer z) := by
  obtain ⟨δ,W,hδ,he,hW,hl⟩ := z.factor
  have hn := z.gap_degree
  rw [he,natDegree_C_mul hδ] at hn
  have eq (i : ℕ) : f.d*atOne r.T i=δ*W.coeff i*z.t^(20-i) := by
    rw [z.read_gap,he,coeff_C_mul]
  obtain ⟨l,hd⟩ : δ*z.t^15∣f.d := by
    obtain ⟨i,hi,hu⟩ := range_one r.not_six
    obtain ⟨v,hv⟩ := hu.exists_right_inv
    obtain ⟨w,hw⟩ := pow_dvd_pow z.t (by omega : 15≤20-i)
    refine ⟨W.coeff i*w*v,?_⟩
    have hh := eq i
    rw [hw] at hh
    linear_combination v*hh-f.d*hv
  let j := (W.map π).natDegree
  have hj : j<10 := natDegree_map_le.trans_lt hn
  have hu : IsUnit (W.coeff j) := by
    apply (residue_ne_zero_iff_isUnit _).mp
    rw [← coeff_map,show j=(W.map π).natDegree from rfl,coeff_natDegree]
    exact leadingCoeff_ne_zero.mpr hW
  obtain ⟨v,hv⟩ := hu.exists_right_inv
  obtain ⟨w,hw⟩ := pow_dvd_pow z.t (by change 4≤j at hl;omega : 20-j≤16)
  obtain ⟨q,hq⟩ : f.d∣δ*z.t^16 := by
    refine ⟨atOne r.T j*v*w,?_⟩
    rw [hw]
    linear_combination -v*w*eq j-δ*z.t^(20-j)*w*hv
  refine ⟨⟨δ,q,l,W,hW,he,hδ,hl,hd,hq,?_⟩⟩
  apply mul_left_cancel₀ (mul_ne_zero hδ (pow_ne_zero 15 z.live))
  rw [← mul_assoc _ l,← hd,← hq,mul_assoc,← pow_succ]

namespace Layer
variable (h : Layer z)

lemma live : h.q≠0 := fun hz => z.live (by rw [h.ratio,hz,mul_zero])

lemma low (i : ℕ) (hi : i≤4) :
    atOne r.T i=h.q*(h.W.coeff i*z.t^(4-i)) := by
  apply mul_left_cancel₀ f.hd
  rw [← mul_assoc,← h.next,z.read_gap,h.factor,coeff_C_mul,show 20-i=16+(4-i) by omega,pow_add]
  ring

lemma high (i : ℕ) (hi : 5 ≤ i) (hi' : i≤20) :
    h.W.coeff i=h.l*atOne r.T i*z.t^(i-5) := by
  have he := z.read_gap i
  rw [h.first,h.factor,coeff_C_mul,show (15:ℕ)=i-5+(20-i) by omega,pow_add] at he
  apply mul_right_cancel₀ (pow_ne_zero (20-i) z.live)
  apply mul_left_cancel₀ h.nonzero
  linear_combination -he

lemma atMost : (h.W.map π).natDegree≤5 := by
  have hn := z.gap_degree
  rw [h.factor,natDegree_C_mul h.nonzero] at hn
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  rw [coeff_map]
  by_cases hi' : i≤20
  · rw [h.high i hi.le hi',map_mul,map_pow,z.small,zero_pow (by omega : i-5≠0),mul_zero]
  rw [coeff_eq_zero_of_natDegree_lt (by omega : h.W.natDegree < i),map_zero]

lemma gain : ∃ k, f.b=h.q^2*k ∧ π k=0 := by
  obtain ⟨b,hb⟩ := z.seven
  refine ⟨h.l^2*z.t^5*b,?_,by simp [z.small]⟩
  rw [hb,h.ratio];ring

end Layer
end MF01.LastGate.ContactLift.Ends.Triple
