import NLA.MF01.BalancedScaled

/-! Simultaneously exhibit both normalizations. In particular, retain the
    informative first residue even when the second output is a pure power. -/
open Polynomial IsLocalRing
namespace MF01.LastGate.Balanced

variable {K : Type*} [Field K] [CharZero K] {V : ValuationSubring K}
  [CharP (ResidueField V) 13] (c : LocalData V 13 13)
local notation "π" => residue V
local notation "ι" => V.subtype

/-- The independent coordinate is already integral in the initial chart. -/
def IntegralCase (d k : V) : Prop :=
  d=1 ∧ g c=ι k ∧ g c∈V ∧ Regular c ∧ γ c=π k*(π c.z)^12 ∧
  (π c.z≠0 ∨ c.Q.map π≠X^6)

/-- The second chart has k=1 and a pure-power output. The first chart
    can be regular or exceptional. Its x^25 and x^13 terms are retained. -/
def ExtraCase (d k : V) : Prop :=
  π d=0 ∧ k=1 ∧ g c∉V ∧ 13=A c*d^7 ∧ c.z^12=d^7*B c ∧
  π c.z=0 ∧ π c.t=0 ∧
  (v c≠0 ∨ γ c≠0 ∨ c.Q.map π≠X^6) ∧
  (Regular c ∨ Exceptional c) ∧
  π (c.z*d)=0 ∧ π (c.t*d^32)=0 ∧
  (c.Q.scaleRoots d).map π=X^6 ∧ (c.P.scaleRoots d).map π=X^32

structure Both (d k : V) : Prop where
  chosen : Chosen c d k
  first_output : c.P.map ι=block (ι c.z) 13 13*(c.Q.map ι)+C (g c)*(H c.z).map ι
  first_A : 13*g c=ι (A c)
  first_B : g c*(ι c.z)^12=ι (B c)
  first_marked : π c.z≠0 ∨ v c≠0 ∨ γ c≠0 ∨ c.Q.map π≠X^6
  first_branches : Regular c ∨ Exceptional c
  second_output : c.P.scaleRoots d=block (c.z*d) 13 13*(c.Q.scaleRoots d)+C k*H (c.z*d)
  second_A : 13*k=A c*d^7
  second_B : k*(c.z*d)^12=B c*d^19
  second_sextic : ∀ i ≤ 6, (c.Q.scaleRoots d).coeff (6-i)=c.Q.coeff (6-i)*d^i
  second_contacts : (X+C (c.z*d))^13 ∣ c.P.scaleRoots d+C (c.t*d^32) ∧
    (X-C (c.z*d))^13 ∣ c.P.scaleRoots d-C (c.t*d^32)
  second_nonzero : c.z*d≠0 ∧ c.t*d^32≠0 ∧ k≠0
  second_rows : Rows c d
  second_marked : π (c.z*d)≠0 ∨ π k≠0 ∨ (c.Q.scaleRoots d).map π≠X^6
  second_residue : (c.P.scaleRoots d).map π=
    frob (π (c.z*d)) (π k*(π (c.z*d))^12) ((c.Q.scaleRoots d).map π)
  second_frob : FrobRows (π (c.z*d)) (π k*(π (c.z*d))^12) ((c.Q.scaleRoots d).map π)
  cases : IntegralCase c d k ∨ ExtraCase c d k

lemma integral_case {k : V} (hk : g c*(ι 1)^7=ι k) : IntegralCase c 1 k := by
  have ha := scaled_k c hk
  have hb := scaled_B c hk
  rw [map_one,one_pow,mul_one] at hk
  rw [one_pow,mul_one] at ha
  rw [one_pow,mul_one,mul_one] at hb
  have hv : v c=0 := (mod_A c).mp (by rw [← ha,map_mul,map_ofNat,char13,zero_mul])
  have hg : γ c=π k*(π c.z)^12 := by rw [γ,← hb,map_mul,map_pow]
  refine ⟨rfl,hk,by rw [hk];exact k.property,regular c hv,hg,?_⟩
  by_cases hz : π c.z=0
  · rw [hz,zero_pow (by decide),mul_zero] at hg
    exact .inr ((((regular c hv).2.1).resolve_left (not_not.mpr hz)).resolve_left
      (not_not.mpr hg))
  exact .inl hz

lemma extra_case {d : V} (hd : π d=0) (hk : g c*(ι d)^7=ι 1) (hg : g c∉V) :
    ExtraCase c d 1 := by
  obtain ⟨ha,hb⟩ := pure_scale c hk
  have hz := nonintegral c hg
  have ht := (reduced_U c).2
  rw [hz,zero_pow (by decide),mul_zero] at ht
  exact ⟨hd,rfl,hg,ha,hb,hz,ht,(marked c).resolve_left (not_not.mpr hz),alternatives c,
    by rw [map_mul,hd,mul_zero],by rw [map_mul,map_pow,hd,zero_pow (by decide),mul_zero],
    by rw [reduce_zero _ hd (monic_Q c),degree_Q],
    by rw [reduce_zero _ hd (monic_P c),c.degP]⟩

lemma both {d k : V} (h : Chosen c d k) : Both c d k := by
  obtain ⟨hd,hk,hb⟩ := h
  have hn : k≠0 := by
    intro e
    rw [e,map_zero] at hk
    exact mul_ne_zero (nzg c) (pow_ne_zero _ (show ι d≠0 from fun f => hd (Subtype.ext f))) hk
  refine ⟨⟨hd,hk,hb⟩,exact_P c,gA c,gB c,marked c,alternatives c,integral_output c hk,
    scaled_k c hk,scaled_B c hk,sextic_coeff c d,contacts c d,
    ⟨mul_ne_zero c.hz hd,mul_ne_zero c.ht (pow_ne_zero _ hd),hn⟩,
    rows c hd,?_,scaled_reduce c hk,frob_rows c hd hk,?_⟩
  · rcases hb with ⟨rfl,_⟩|⟨_,rfl,_⟩
    · rw [mul_one,scaleRoots_one]
      exact (integral_case c hk).2.2.2.2.2.imp_right Or.inr
    exact .inr (.inl (by rw [map_one];exact one_ne_zero))
  rcases hb with ⟨rfl,_⟩|⟨he,rfl,hg⟩
  · exact .inl (integral_case c hk)
  exact .inr (extra_case c he hk hg)

theorem normalize [IsAlgClosed K] : ∃ d k : V, Both c d k := by
  obtain ⟨d,k,h⟩ := choose c
  exact ⟨d,k,both c h⟩

theorem from_candidate (hc : Candidate 13 13) :
    ∃ V : ValuationSubring AlgClosureReal, ∃ _hV : CharP (ResidueField V) 13,
      ∃ (c : LocalData V 13 13) (d k : V), Both c d k := by
  obtain ⟨V,hV,⟨c⟩⟩ :=
    local_data hc (by decide) (by decide) (by decide : Nat.Prime 13) (by decide)
  exact ⟨V,hV,c,normalize c⟩

end MF01.LastGate.Balanced
