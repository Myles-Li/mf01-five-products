import NLA.MF01.JetAxialResidual19

open Polynomial IsLocalRing
namespace MF01.Hermite19.Jets.Axis
open JetRadix Axial

variable {V : ValuationSubring K}
local notation "π" => residue V

structure Case (V : ValuationSubring K) where
  z : V
  a : V
  b : V
  nz : z≠0
  na : a≠0
  rz : residue V z=0
  ra : residue V a=0
  rb : residue V b=0
  relation : a*z^8*3985034625=19*b
  constraints : ∀ I : Ideal V, (∀ r ∈ I, residue V r=0) →
    EvenNegligible (Ideal.Quotient.mk I z) (Ideal.Quotient.mk I a) 8 →
    (∃ t, Fits (Ideal.Quotient.mk I z) (Ideal.Quotient.mk I a) (Ideal.Quotient.mk I b) t) →
    b ∈ I ∧ z^57 ∈ I ∧ quintic z a ∈ I

variable (c : CollisionInput V)

lemma local_map_ax {s : ResidueField V} (hs : c.m.map π=X^4+C s) :
    (localM c).map π=1+C s*X^4 := by
  rw [localM,← reflect_map,map_taylor,map_neg,c.collide,neg_zero,taylor_zero,hs]
  ext i
  rw [coeff_reflect,coeff_add,coeff_X_pow,coeff_C,coeff_add,coeff_one,coeff_C_mul_X_pow]
  by_cases hi : i≤4
  · rw [revAt_le hi]
    by_cases hi0 : i=0
    · simp [hi0]
    by_cases hi4 : i=4
    · simp [hi4]
    simp [hi0,hi4,show 4-i≠4 by omega,show 4-i≠0 by omega]
  rw [revAt_eq_self_of_lt (by omega)]
  simp [show i≠0 by omega,show i≠4 by omega]

variable [CharP (ResidueField V) 19]

lemma unit_nat (V : ValuationSubring K) [CharP (ResidueField V) 19]
    (n : ℕ) (hn : ¬19 ∣ n) : IsUnit (n:V) := by
  apply Cubic19.unit_of_residue
  rw [map_natCast]
  exact cast19_ne _ hn

omit [CharP (ResidueField V) 19] in
lemma na : c.a≠0 := by
  intro h
  have e := c.relation
  rw [h,zero_mul] at e
  exact mul_ne_zero (show (19:V)≠0 by norm_num) c.difference e.symm

theorem chart {r : ResidueField V} (hr : c.m.map π=X^4+C r) (hn : r≠0) :
    Nonempty (Case V) := by
  have h4 : π ((localM c).coeff 4)=r := by
    rw [← coeff_map,local_map_ax c hr,coeff_add,coeff_C_mul_X_pow,if_pos rfl,
      coeff_one,if_neg (by decide),zero_add]
  obtain ⟨w,hw⟩ := (Cubic19.unit_of_residue (h4.trans_ne hn)).exists_right_inv
  obtain ⟨u,hu⟩ := Cubic19.value_root w (n:=4) (by decide)
  rw [← hu] at hw
  have hne : u≠0 := by
    intro h
    rw [h,zero_pow (by decide),mul_zero] at hw
    exact zero_ne_one hw
  have hu' : r*(π u)^4=1 := by rw [← h4,← map_pow,← map_mul,hw,map_one]
  let z := c.z*u
  let a := c.a*u^5
  let b := (c.b*3985034625)*u^13
  have rz : π z=0 := by simp [z,c.collide]
  have ra : π a=0 := by simp [a,c.first_vanishes]
  have rb : π b=0 := by simp [b,c.second_vanishes]
  refine ⟨⟨z,a,b,mul_ne_zero c.distance hne,mul_ne_zero (na c) (pow_ne_zero _ hne),
    rz,ra,rb,?_,?_⟩⟩
  · change c.a*u^5*(c.z*u)^8*3985034625=19*((c.b*3985034625)*u^13)
    rw [show c.a*u^5*(c.z*u)^8*3985034625=c.a*c.z^8*(3985034625*u^13) by ring,c.relation]
    ring
  rintro I hI h8 ⟨t,ht⟩
  let f := Ideal.Quotient.mk I
  obtain ⟨S,Q,L,h⟩ := original_rows c
  have he := JetRadix.Rows.rescale u h
  rw [comp_original] at he
  have hm : ((localM c).comp (C u*X)).coeff 4=1 := by rw [comp_coeff,hw]
  have hm0 : ((localM c).comp (C u*X)).coeff 0=1 := by rw [comp_coeff,local_one,pow_zero,one_mul]
  have hm' : ((localM c).comp (C u*X)).map π=1+X^4 := by
    rw [map_comp,local_map_ax c hr,Polynomial.map_mul,map_C,map_X,add_comp,one_comp,
      mul_comp,C_comp,pow_comp,X_comp,mul_pow,← mul_assoc,← map_pow C,← map_mul C,hu',map_one,one_mul]
  have hd : IsUnit (az.d:V) := by
    change IsUnit ((1084704956160:ℤ):V)
    rw [Int.cast_ofNat]
    exact_mod_cast unit_nat V 1084704956160 (by decide)
  have hg : IsUnit (qb.d:V) := by
    change IsUnit ((32928000:ℤ):V)
    rw [Int.cast_ofNat]
    exact_mod_cast unit_nat V 32928000 (by decide)
  obtain ⟨v,hv⟩ := hd.exists_left_inv
  obtain ⟨k,hk⟩ := hg.exists_left_inv
  obtain ⟨e1,e2,e3⟩ := joint_vanish z a b v k f
    (fun x hx => hI _ (Ideal.Quotient.eq_zero_iff_mem.mp (RingHom.mem_ker.mp hx)))
    (two_unit V) rz ra rb hv hk ht (comp_degree u _ (local_degree c)) hm0 hm hm' he
  have hv' : f v*(az.d:V ⧸ I)=1 := by rw [← map_intCast f,← map_mul,hv,map_one]
  have hk' : f k*(qb.d:V ⧸ I)=1 := by rw [← map_intCast f,← map_mul,hk,map_one]
  obtain ⟨hb,hz,hq⟩ := annihilate _ _ _ _ _ hv' hk'
    (by simpa only [map_natCast,Nat.cast_ofNat,map_ofNat] using (unit_nat V 22900899840 (by decide)).map f)
    (by simpa only [map_natCast,Nat.cast_ofNat,map_ofNat] using (unit_nat V 16 (by decide)).map f)
    h8 e1 e2 e3
  refine ⟨Ideal.Quotient.eq_zero_iff_mem.mp hb,Ideal.Quotient.eq_zero_iff_mem.mp ?_,
    Ideal.Quotient.eq_zero_iff_mem.mp ?_⟩
  · rw [map_pow]
    exact hz
  change f (quintic z a)=0
  simp only [quintic,map_mul,map_ofNat,map_neg,map_pow,map_add,map_sub]
  exact hq

end MF01.Hermite19.Jets.Axis
