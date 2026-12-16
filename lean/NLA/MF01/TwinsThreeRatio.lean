import NLA.MF01.TwinsThree

/-! Solve the last three scalar equations. First solve for s and
then b as multiples of the leading coefficient h. In particular this
does not assume that h attains the same scale as the quotient. -/
open Polynomial IsLocalRing
namespace MF01.LastGate.ContactLift.Ends.Twins
open Zoom
variable {V : ValuationSubring AlgClosureReal}
local notation "π" => residue V


variable {t h b e l m s : V} {A R : Row → V}
namespace Three

lemma ratio (a : Three t l m h b e s A R) (ht : t≠0) (hf : π (A .fifth)≠0) :
    ∃ k : V, s=t*h*k ∧ k*A .fifth=2*e-h*R .fifth := by
  obtain ⟨v,hv⟩ := ((residue_ne_zero_iff_isUnit _).mp hf).exists_right_inv
  let k := (2*e-h*R .fifth)*v
  have hk : k*A .fifth=2*e-h*R .fifth := by
    unfold k;rw [mul_right_comm, mul_assoc,hv,mul_one]
  refine ⟨k,?_,hk⟩
  apply mul_left_cancel₀ (mul_ne_zero ht (show A .fifth≠0 from fun hz => hf (by rw [hz,map_zero])))
  linear_combination -a.fifth-t^2*h*hk

variable [CharP (ResidueField V) 13]

lemma middle (a : Three t l m h b e s A R) (ht : t≠0) (hh : π h=0)
    (hl : π l= -1) (hm : π m=0) (he : π e≠0)
    (ha : π (A .skew)=2*π (A .fifth))
    {k : V} (hs : s=t*h*k) (hk : k*A .fifth=2*e-h*R .fifth) :
    ∃ r : V, b=h*r ∧ π r=4 := by
  have h4 : (4:ResidueField V)≠0 := by
    rw [show (4:ResidueField V)=2^2 by norm_num];exact pow_ne_zero _ two_unit13
  have hu : π (4*e)≠0 := by rw [map_mul,map_ofNat];exact mul_ne_zero h4 he
  obtain ⟨v,hv⟩ := ((residue_ne_zero_iff_isUnit _).mp hu).exists_right_inv
  let w := k*A .skew+h*R .skew-2*e*(4*m-6*l^2)
  have hr : w*v*(4*e)=w := by rw [mul_right_comm,mul_assoc,hv,mul_one]
  refine ⟨w*v,?_,?_⟩
  · apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 2 ht) (show 4*e≠0 from fun hz => hu (by rw [hz,map_zero])))
    have hh' := a.skew
    rw [hs] at hh'
    unfold w at hr ⊢
    linear_combination hh'-t^2*h*hr
  have hu' := congrArg π hr
  have hk' := congrArg π hk
  have hw : π w=π k*π (A .skew)+π h*π (R .skew)-2*π e*(4*π m-6*π l^2) := by
    unfold w;simp only [map_add,map_mul,map_sub,map_ofNat,map_pow]
  rw [map_mul,hw,ha,hh,hl,hm] at hu'
  rw [map_mul,map_sub,map_mul,map_ofNat,map_mul,hh] at hk'
  apply mul_right_cancel₀ hu
  rw [show π (4*e)=4*π e by rw [map_mul,map_ofNat]] at hu' ⊢
  linear_combination hu'+2*hk'

end Three

end MF01.LastGate.ContactLift.Ends.Twins
