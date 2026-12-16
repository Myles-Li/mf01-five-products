import NLA.MF01.TwinsJointHigh

/-! Record an exact division together with the residue of its quotient.
The residue may vanish. Division always precedes reduction. -/
open Polynomial IsLocalRing
namespace MF01.LastGate.ContactLift.Ends.Twins
open Zoom
variable {V : ValuationSubring AlgClosureReal}
local notation "π" => residue V


def AtOrder (μ x : V) (a : ResidueField V) : Prop :=
  ∃ q : V, x=μ*q ∧ π q=a

variable {s t μ x y : V} {a b : ResidueField V}

lemma AtOrder.dvd (h : AtOrder μ x a) : μ∣x := by
  obtain ⟨q,hq,_⟩ := h
  exact ⟨q,hq⟩

lemma AtOrder.unique (h : AtOrder μ x a) (g : AtOrder μ x b) (hm : μ≠0) : a=b := by
  obtain ⟨p,hp,rfl⟩ := h
  obtain ⟨q,hq,rfl⟩ := g
  rw [mul_left_cancel₀ hm (hp.symm.trans hq)]

lemma AtOrder.change (h : AtOrder μ x a) (he : μ=s*t) :
    AtOrder s x (π t*a) := by
  obtain ⟨p,hp,rfl⟩ := h
  exact ⟨t*p,by rw [hp,he,mul_assoc],map_mul π _ _⟩

lemma AtOrder.erased (h : AtOrder μ x a) (hm : μ≠0) (he : x=μ*t*y) (ht : π t=0) :
    a=0 := h.unique ⟨t*y,by rw [he,mul_assoc],by rw [map_mul,ht,zero_mul]⟩ hm

lemma AtOrder.unscale (h : AtOrder μ x a) (he : s=μ*t) (ht : π t≠0) :
    AtOrder s x (a/π t) := by
  obtain ⟨p,hp,rfl⟩ := h
  obtain ⟨v,hv⟩ := ((residue_ne_zero_iff_isUnit _).mp ht).exists_right_inv
  refine ⟨p*v,?_,?_⟩
  · rw [he,hp];linear_combination -μ*p*hv
  apply (eq_div_iff ht).mpr
  rw [← map_mul,mul_assoc,mul_comm v,hv,mul_one]

variable {i : ℕ} {P T M : V[X]}

lemma Compare.orders (h : Compare t 16 6 i (P^2) T) (hi : 7 < i) (he : T=C μ*M) :
    AtOrder μ (t*(P^2).coeff 5) (π (M.coeff 5)) ∧
    AtOrder μ ((P^2).coeff 6) (π (M.coeff 6)) ∧
    AtOrder (t*μ) ((P^2).coeff 7) (π (M.coeff 7)) := by
  have h5 := h.early 5 (by decide)
  have h6 := h.early 6 le_rfl
  have h7 := h.late 7 (by decide) hi
  rw [he,coeff_C_mul,show 6-5=(1:ℕ) by decide,pow_one,mul_comm ((P^2).coeff 5)] at h5
  rw [he,coeff_C_mul,Nat.sub_self,pow_zero,mul_one] at h6
  rw [he,coeff_C_mul,show 7-6=(1:ℕ) by decide,pow_one,← mul_assoc] at h7
  exact ⟨⟨_,h5.symm,rfl⟩,⟨_,h6.symm,rfl⟩,⟨_,h7,rfl⟩⟩

end MF01.LastGate.ContactLift.Ends.Twins
