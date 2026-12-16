import NLA.MF01.TwinsThreeRatio

/-! The sixth row now bounds the top term by t squared.
The zero case is retained explicitly. -/
open Polynomial IsLocalRing
namespace MF01.LastGate.ContactLift.Ends.Twins
open Zoom
variable {V : ValuationSubring AlgClosureReal}
local notation "π" => residue V


variable {t h b e l m s k r : V} {A R : Row → V}
variable [CharP (ResidueField V) 13]

lemma Three.bound (a : Three t l m h b e s A R) (ht : π t=0)
    (hs : s=t*h*k) (hb : b=h*r) (hr : π r=4) :
    ∃ g : V, h=t^2*g ∧ (h=0 ∨ g*(2*r-t^2*R .sixth)=k*A .sixth) := by
  by_cases hh : h=0
  · exact ⟨0,by rw [hh,mul_zero],.inl hh⟩
  have hu : π (2*r-t^2*R .sixth)≠0 := by
    rw [map_sub,map_mul,map_ofNat,hr,map_mul,map_pow,ht]
    norm_num
    exact_mod_cast (show ((8:ℕ):ResidueField V)≠0 from fun hz => (by decide : ¬13∣8)
      ((CharP.cast_eq_zero_iff _ 13 8).mp hz))
  obtain ⟨v,hv⟩ := ((residue_ne_zero_iff_isUnit _).mp hu).exists_right_inv
  have he : h*(2*r-t^2*R .sixth)=t^2*k*A .sixth := by
    apply mul_left_cancel₀ hh
    have hh' := a.sixth
    rw [hs,hb] at hh'
    linear_combination hh'
  refine ⟨k*A .sixth*v,?_,.inr ?_⟩
  · linear_combination v*he-h*hv
  rw [mul_right_comm, mul_assoc (k*A .sixth),hv,mul_one]

omit [CharP (ResidueField V) 13] in
lemma Three.residue_rule {g : V} {w u : ResidueField V} (ht : π t=0) (hh : π h=0)
    (hr : π r=4) (hf : π (A .fifth)=w) (ha : π (A .sixth)=2*(-u-10*w))
    (hk : k*A .fifth=2*e-h*R .fifth)
    (hg : g*(2*r-t^2*R .sixth)=k*A .sixth)
    (h2 : (2:ResidueField V)≠0) :
    2*π g*w=π e*(-u-10*w) := by
  have he := congrArg π hg
  have hk' := congrArg π hk
  simp only [map_mul,map_sub,map_ofNat,map_pow,ht,hh,hr,ha,hf,zero_pow (by decide : (2:ℕ)≠0),
    zero_mul,sub_zero] at he hk'
  apply mul_left_cancel₀ (pow_ne_zero 2 h2)
  linear_combination w*he+2*(-u-10*w)*hk'

end MF01.LastGate.ContactLift.Ends.Twins
