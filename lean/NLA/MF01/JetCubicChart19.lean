import NLA.MF01.JetExcludeAxial19

/-! Only two normalized cases remain. Both carry a single integral
    element v with v^3=77v+231. Its residue fixes the constant quartic. -/
open Polynomial IsLocalRing
namespace MF01.Hermite19.Jets.Cubic
open JetRadix

structure Case (V : ValuationSubring K) where
  z : V
  a : V
  b : V
  v : V
  r : ResidueField V
  nz : z≠0
  na : a≠0
  nb : b≠0
  rz : residue V z=0
  ra : residue V a=0
  rb : residue V b=0
  parameters : a*z^8*3985034625=19*b
  root : relation v
  shape : equation r=0
  fix : 140*r=4*(residue V v)^2-28*residue V v-77
  m : V[X]
  s : V[X]
  q : V[X]
  l : V[X]
  degree : m.natDegree≤4
  one : m.coeff 0=1
  rows : JetRadix.Rows 1 (original z a b m) s q l 0 0 0
  branches : (m.coeff 2=1 ∧ m.map (residue V)=1+X^2+C r*X^4) ∨
    (m.coeff 1=2 ∧ m.map (residue V)=(1+X+C r*X^2)^2)

variable {V : ValuationSubring K}
local notation "π" => residue V

lemma reflect_sq {F : Type*} [Field F] (t k : F) :
    reflect 4 ((X^2+C t*X+C k)^2)=(1+C t*X+C k*X^2)^2 := by
  have h : reflect 2 (X^2+C t*X+C k)=1+C t*X+C k*X^2 := by
    ext i
    rw [coeff_reflect,coeff_add,coeff_add,coeff_X_pow,coeff_C_mul_X,coeff_C,
      coeff_add,coeff_add,coeff_one,coeff_C_mul_X,coeff_C_mul_X_pow]
    by_cases hi : i≤2
    · rw [revAt_le hi]
      have : i=0 ∨ i=1 ∨ i=2 := by omega
      rcases this with rfl|rfl|rfl <;> norm_num
    rw [revAt_eq_self_of_lt (by omega)]
    simp [show i≠0 by omega,show i≠1 by omega,show i≠2 by omega]
  have hd : (X^2+C t*X+C k).natDegree≤2 := by compute_degree!
  rw [sq (X^2+C t*X+C k),sq (1+C t*X+C k*X^2),show (4:ℕ)=2+2 by rfl,
    reflect_mul _ _ hd hd,h]

lemma reflect_even {F : Type*} [Field F] (y k : F) :
    reflect 4 (X^4+C y*X^2+C k)=1+C y*X^2+C k*X^4 := by
  ext i
  rw [coeff_reflect,coeff_add,coeff_add,coeff_X_pow,coeff_C_mul_X_pow,coeff_C,
    coeff_add,coeff_add,coeff_one,coeff_C_mul_X_pow,coeff_C_mul_X_pow]
  by_cases hi : i≤4
  · rw [revAt_le hi]
    have : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 := by omega
    rcases this with rfl|rfl|rfl|rfl|rfl <;> norm_num
  rw [revAt_eq_self_of_lt (by omega)]
  simp [show i≠0 by omega,show i≠2 by omega,show i≠4 by omega]

variable [CharP (ResidueField V) 19]
variable (c : CollisionInput V)

lemma normalize {u : V} (hu : u≠0) {r : ResidueField V} (hr : equation r=0)
    (h : (((localM c).comp (C u*X)).coeff 2=1 ∧
      ((localM c).comp (C u*X)).map π=1+X^2+C r*X^4) ∨
      (((localM c).comp (C u*X)).coeff 1=2 ∧
       ((localM c).comp (C u*X)).map π=(1+X+C r*X^2)^2)) : Nonempty (Case V) := by
  obtain ⟨v,hv,he⟩ := lift hr
  obtain ⟨S,Q,L,H⟩ := original_rows c
  have e := JetRadix.Rows.rescale u H
  rw [comp_original] at e
  refine ⟨⟨c.z*u,c.a*u^5,c.b*3985034625*u^13,v,r,mul_ne_zero c.distance hu,
    mul_ne_zero (Axis.na c) (pow_ne_zero _ hu),?_,?_,?_,?_,?_,hv,hr,he,_,_,_,_,
    comp_degree u _ (local_degree c),?_,e,h⟩⟩
  · exact mul_ne_zero (mul_ne_zero c.difference (by norm_num)) (pow_ne_zero _ hu)
  · simp [c.collide]
  · simp [c.first_vanishes]
  · simp [c.second_vanishes]
  · rw [show c.a*u^5*(c.z*u)^8*3985034625=c.a*c.z^8*(3985034625*u^13) by ring,c.relation]
    ring
  rw [comp_coeff,local_one,pow_zero,one_mul]

theorem normalize_even {y k : ResidueField V} (hm : c.m.map π=X^4+C y*X^2+C k)
    (h : y*(y^2+11*k)*(y^4+10*y^2*k+17*k^2)=0) : Nonempty (Case V) := by
  have hy : y≠0 := fun he => no_axial c k (by simpa only [he,map_zero,zero_mul,add_zero] using hm)
  have hl : (localM c).map π=1+C y*X^2+C k*X^4 := by
    rw [localM,← reflect_map,map_taylor,map_neg,c.collide,neg_zero,taylor_zero,hm,reflect_even]
  have h2 : π ((localM c).coeff 2)=y := by
    rw [← coeff_map,hl]
    norm_num [coeff_add,coeff_C_mul_X_pow,coeff_one]
  obtain ⟨w,hw⟩ := (Cubic19.unit_of_residue (h2.trans_ne hy)).exists_right_inv
  obtain ⟨u,hu⟩ := Cubic19.value_root w (n:=2) (by decide)
  rw [← hu] at hw
  have hn : u≠0 := by
    intro he
    rw [he,zero_pow (by decide),mul_zero] at hw
    exact zero_ne_one hw
  have hu' : y*(π u)^2=1 := by rw [← h2,← map_pow,← map_mul,hw,map_one]
  apply normalize c hn (from_even hu' h)
  left
  refine ⟨by rw [comp_coeff,hw],?_⟩
  rw [map_comp,hl,Polynomial.map_mul,map_C,map_X,add_comp,add_comp,one_comp,
    mul_comp,C_comp,pow_comp,X_comp,mul_comp,C_comp,pow_comp,X_comp,
    mul_pow,mul_pow,← mul_assoc,← mul_assoc,← map_pow C,← map_pow C,
    ← map_mul C,← map_mul C,hu',map_one,one_mul]

theorem normalize_square {x k : ResidueField V} (hx : x≠0)
    (hm : c.m.map π=(X^2+C (10*x)*X+C k)^2)
    (h : (k-3*x^2)*(k^2+13*x^2*k+16*x^4)=0) : Nonempty (Case V) := by
  have hl : (localM c).map π=(1+C (10*x)*X+C k*X^2)^2 := by
    rw [localM,← reflect_map,map_taylor,map_neg,c.collide,neg_zero,taylor_zero,hm,reflect_sq]
  have h1 : π ((localM c).coeff 1)=x := by
    have hp : (19:ResidueField V)=0 := by exact_mod_cast CharP.cast_eq_zero _ 19
    rw [← coeff_map,hl,show (1+C (10*x)*X+C k*X^2)^2=
      1+C x*X+C ((10*x)^2+2*k)*X^2+C (20*x*k)*X^3+C (k^2)*X^4 by
        rw [show C x*X=C (20*x)*X by rw [show 20*x=x by linear_combination x*hp]]
        simp only [map_mul,map_add,map_pow,map_ofNat];ring]
    norm_num only [coeff_add,coeff_C_mul_X_pow,coeff_C_mul_X,coeff_one,if_true,if_false,zero_add,add_zero]
  obtain ⟨u,hu⟩ := ((Cubic19.unit_of_residue (h1.trans_ne hx)).dvd : (localM c).coeff 1∣2)
  have hn : u≠0 := by
    intro he
    rw [he,mul_zero] at hu
    exact (two_unit V).ne_zero hu
  have hu' : 10*x*π u=1 := by
    have hp : (19:ResidueField V)=0 := by exact_mod_cast CharP.cast_eq_zero _ 19
    have he := congrArg π hu
    rw [map_ofNat,map_mul,h1] at he
    linear_combination -10*he+hp
  apply normalize c hn (from_square hu' h)
  right
  refine ⟨by rw [comp_coeff,pow_one,← hu],?_⟩
  rw [map_comp,hl,Polynomial.map_mul,map_C,map_X,pow_comp,add_comp,add_comp,one_comp,
    mul_comp,C_comp,X_comp,mul_comp,C_comp,pow_comp,X_comp,mul_pow,
    ← mul_assoc,← mul_assoc,← map_pow C,← map_mul C,← map_mul C,hu',map_one,one_mul]

theorem cases (c : CollisionInput V) : Nonempty (Case V) := by
  rcases remaining_cases c with ⟨y,k,hm,_,he⟩|⟨hx,k,he,hm⟩
  · exact normalize_even c hm he
  exact normalize_square c hx hm he

theorem both_cubic (hc : Candidate 9 19) :
    ∃ V : ValuationSubring K, CharP (ResidueField V) 19 ∧ Nonempty (Case V) := by
  obtain ⟨V,hp,c,_⟩ := remaining_collision hc
  let _ : CharP (ResidueField V) 19 := hp
  exact ⟨V,hp,cases c⟩

end MF01.Hermite19.Jets.Cubic
