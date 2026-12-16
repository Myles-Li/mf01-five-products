import NLA.MF01.TwinsCubicData

/-! Integer interpolation for the middle column. The factor five
avoids division before reduction, and the two main cubic terms cancel exactly. -/
open Polynomial IsLocalRing
namespace MF01.LastGate.ContactLift.Ends.Twins
open Zoom
variable {R : Type*} [CommRing R]


lemma middle_sum {J : R[X]} (hd : J.natDegree≤6) :
    5*(J.coeff 5+4*J.coeff 6) =
      -5*J.coeff 1-4*J.coeff 2-J.coeff 3+5*(taylor 1 J).coeff 1-
      6*(taylor 1 J).coeff 2+4*(taylor 1 J).coeff 3 := by
  have he : J=pack 7 J.coeff := by
    ext i
    rw [coeff_pack]
    split
    · rfl
    exact coeff_eq_zero_of_natDegree_lt (hd.trans_lt (by omega))
  rw [congrArg (taylor 1) he]
  simp only [pack,Finset.sum_range_succ,Finset.sum_range_zero,map_add,map_zero,taylor_mul,
    taylor_C,taylor_pow,taylor_X,coeff_add,coeff_C_mul,coeff_X_add_C_pow]
  norm_num [Nat.choose]
  ring

variable {V : ValuationSubring AlgClosureReal}
local notation "π" => residue V

def ThreeRows (t : V) (J : V[X]) (b : ResidueField V) (c : V) (d : ResidueField V) : Prop :=
  ∃ u v w : V, J.coeff 1=t^2*u ∧ J.coeff 2=t*v ∧ π v=b ∧ J.coeff 3=c+t*w ∧ π w=d

lemma middle_entry [CharP (ResidueField V) 13] {Z B : V[X]} {t a w : V} {x : ResidueField V}
    (ht : π t=0) (hd : Z.natDegree≤6)
    (hl : ThreeRows t Z (6*x^14) (4*a^13) (9*x^14))
    (hr : ThreeRows t (taylor 1 Z+C w) (x^14) (a^13) (11*x^14)) :
    NextEntry t (project B Z) (x^14) := by
  obtain ⟨u,v,k,hu,hv,hv',hk,hk'⟩ := hl
  obtain ⟨p,q,r,hp,hq,hq',hr,hr'⟩ := hr
  norm_num only [coeff_add,coeff_C,add_zero,if_false] at hp hq hr
  let y := -5*t*u-4*v-k+5*t*p-6*q+4*r
  have he : 5*(Z.coeff 5+4*Z.coeff 6)=t*y := by
    rw [middle_sum hd,hu,hv,hk,hp,hq,hr];unfold y;ring
  have h5 : π (5:V)≠0 := by
    rw [map_ofNat]
    exact_mod_cast (show ((5:ℕ):ResidueField V)≠0 from fun hz => (by decide : ¬13∣5)
      ((CharP.cast_eq_zero_iff _ 13 5).mp hz))
  obtain ⟨b,hb⟩ := ((residue_ne_zero_iff_isUnit _).mp h5).exists_right_inv
  refine ⟨b*y,?_,?_⟩
  · have hh : rem8 B Z=Z := by
      rw [rem8,coeff_eq_zero_of_natDegree_lt (hd.trans_lt (by decide : 6<8)),map_zero,
        zero_mul,sub_zero]
    simp only [testRow,project,hh]
    linear_combination b*he-(Z.coeff 5+4*Z.coeff 6)*hb
  apply mul_left_cancel₀ h5
  rw [← map_mul,← mul_assoc,hb,one_mul]
  unfold y
  simp only [map_mul,map_sub,map_add,map_neg,map_ofNat,ht,hv',hk',hq',hr']
  ring

end MF01.LastGate.ContactLift.Ends.Twins
