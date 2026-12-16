import NLA.MF01.TwinsEqualRight

/-! Two integer interpolation identities give exactly the two projected rows
needed for the final obstruction. -/
open Polynomial IsLocalRing
namespace MF01.LastGate.ContactLift.Ends.Twins
open Zoom
variable {R : Type*} [CommRing R]


lemma sixth_sum {J : R[X]} (hd : J.natDegree≤6) :
    2*J.coeff 6= -2*J.coeff 1-2*J.coeff 2-J.coeff 3+2*(taylor 1 J).coeff 1-
      2*(taylor 1 J).coeff 2+(taylor 1 J).coeff 3 := by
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

lemma AtOrder.scalar {a t x y : V} {b : ResidueField V}
    (ha : π a≠0) (he : a*x=t*y) (hb : π y=π a*b) : AtOrder t x b := by
  obtain ⟨v,hv⟩ := ((residue_ne_zero_iff_isUnit _).mp ha).exists_right_inv
  refine ⟨v*y,?_,?_⟩
  · linear_combination v*he-x*hv
  apply mul_left_cancel₀ ha
  rw [← map_mul,← mul_assoc,hv,one_mul,hb]

lemma middle_two [CharP (ResidueField V) 13] {Z B : V[X]} {t w : V} {x : ResidueField V}
    (ht : π t=0) (hd : Z.natDegree≤6)
    (hl : ThreeRows t Z (2*x) 0 0) (hr : ThreeRows t (taylor 1 Z+C w) 0 0 0) :
    AtOrder t (project B Z .sixth) (-2*x) ∧ AtOrder t (testRow (project B Z)) x := by
  obtain ⟨u,v,k,hu,hv,hv',hk,hk'⟩ := hl
  obtain ⟨p,q,r,hp,hq,hq',hr,hr'⟩ := hr
  norm_num only [coeff_add,coeff_C,add_zero,if_false] at hp hq hr
  have hh : rem8 B Z=Z := by
    rw [rem8,coeff_eq_zero_of_natDegree_lt (hd.trans_lt (by decide : 6<8)),map_zero,
      zero_mul,sub_zero]
  simp only [testRow,project,hh]
  constructor
  · apply AtOrder.scalar (a:=2) (y:= -2*t*u-2*v-k+2*t*p-2*q+r)
    · rw [map_ofNat];exact two_unit13
    · rw [sixth_sum hd,hu,hv,hk,hp,hq,hr];ring
    simp only [map_mul,map_sub,map_add,map_neg,map_ofNat,ht,hv',hk',hq',hr'];ring
  apply AtOrder.scalar (a:=5) (y:= -5*t*u-4*v-k+5*t*p-6*q+4*r)
  · rw [map_ofNat]
    exact_mod_cast (show ((5:ℕ):ResidueField V)≠0 from fun hz => (by decide : ¬13∣5)
      ((CharP.cast_eq_zero_iff _ 13 5).mp hz))
  · rw [middle_sum hd,hu,hv,hk,hp,hq,hr];ring
  simp only [map_mul,map_sub,map_add,map_neg,map_ofNat,ht,hv',hk',hq',hr']
  linear_combination -x*(Outer.thirteen (R:=ResidueField V))

end MF01.LastGate.ContactLift.Ends.Twins
