import NLA.MF01.BalancedDilation

/-! Pass from the normalization of the integral output to the
    normalization including the independent coordinate g. -/
open Polynomial IsLocalRing
namespace MF01.LastGate.Balanced

variable {K : Type*} [Field K] {V : ValuationSubring K}
local notation "π" => residue V
local notation "ι" => V.subtype

lemma root_seven [IsAlgClosed K] (l : V) : ∃ d : V, d^7=l := by
  obtain ⟨y,hy⟩ := IsAlgClosed.exists_pow_nat_eq (ι l) (n:=7) (by decide)
  have hm : y∈V := by
    rcases V.mem_or_inv_mem y with h|h
    · exact h
    by_cases he : y=0
    · rw [he];exact V.zero_mem
    have hw : ι l*(y⁻¹)^6=y := by
      rw [← hy,pow_succ' _ 6,mul_assoc,← mul_pow,mul_inv_cancel₀ he,one_pow,mul_one]
    rw [← hw]
    exact mul_mem l.property (pow_mem h _)
  exact ⟨⟨y,hm⟩,Subtype.ext hy⟩

variable [CharZero K] (c : LocalData V 13 13)

def Chosen (d k : V) : Prop :=
  d≠0 ∧ g c*(ι d)^7=ι k ∧
    ((d=1 ∧ g c∈V) ∨ (π d=0 ∧ k=1 ∧ g c∉V))

lemma choose [IsAlgClosed K] : ∃ d k : V, Chosen c d k := by
  by_cases hg : g c∈V
  · refine ⟨1,⟨g c,hg⟩,one_ne_zero,?_,.inl ⟨rfl,hg⟩⟩
    rw [map_one,one_pow,mul_one]
    rfl
  have hn := mt (g_integral c).mpr hg
  obtain ⟨l,hl⟩ := ((PreValuationRing.iff_dvd_total.mp
    (inferInstance : PreValuationRing V)).total (A c) 13).resolve_right hn
  have hl0 : π l=0 := by
    by_contra hu
    obtain ⟨x,hx⟩ := ((residue_ne_zero_iff_isUnit _).mp hu).exists_right_inv
    exact hn ⟨x,by rw [hl,mul_assoc,hx,mul_one]⟩
  obtain ⟨d,hd⟩ := root_seven l
  have hd0 : d≠0 := by
    intro he
    rw [← hd,he,zero_pow (by decide),mul_zero] at hl
    exact (by norm_num : (13:V)≠0) hl
  refine ⟨d,1,hd0,?_,.inr ⟨?_,rfl,hg⟩⟩
  · apply mul_left_cancel₀ (show (13:K)≠0 by norm_num)
    rw [← mul_assoc,gA,← map_pow,hd,← map_mul,← hl,map_ofNat,map_one,mul_one]
  exact eq_zero_of_pow_eq_zero (n:=7) (by rw [← map_pow,hd,hl0])

variable {d k : V}

lemma scaled_k (hk : g c*(ι d)^7=ι k) : 13*k=A c*d^7 := by
  apply Subtype.ext
  change ι (13*k)=ι (A c*d^7)
  rw [map_mul,map_ofNat,← hk,← mul_assoc,gA,map_mul,map_pow]

lemma scaled_B (hk : g c*(ι d)^7=ι k) : k*(c.z*d)^12=B c*d^19 := by
  apply Subtype.ext
  change ι (k*(c.z*d)^12)=ι (B c*d^19)
  rw [map_mul,← hk,map_pow,map_mul ι c.z,map_mul ι (B c),map_pow,← gB]
  ring

lemma nonintegral (hg : g c∉V) : π c.z=0 := by
  by_contra h
  obtain ⟨x,hx⟩ := (((residue_ne_zero_iff_isUnit _).mp h).pow 12).exists_right_inv
  apply hg
  apply (g_integral c).mpr
  refine ⟨B c*x,?_⟩
  rw [← mul_assoc,← relation,mul_assoc,hx,mul_one]

lemma pure_scale (hk : g c*(ι d)^7=ι 1) :
    13=A c*d^7 ∧ c.z^12=d^7*B c := by
  have he := scaled_k c hk
  rw [mul_one] at he
  exact ⟨he,mul_left_cancel₀ (nzA c) (by rw [← mul_assoc,← he,relation])⟩

end MF01.LastGate.Balanced
