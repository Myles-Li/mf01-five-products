import NLA.MF01.ContactRetain

/-! The first principal direction gives integral left and right
quadratics whose parameters are compared without a uniformizer. -/
open Polynomial IsLocalRing
namespace MF01.LastGate.ContactLift.Pair
open Local
variable {V : ValuationSubring AlgClosureReal} [CharP (ResidueField V) 13]
local notation "π" => residue V
local instance : Fact (Nat.Prime 13) := ⟨by decide⟩

theorem factors (c : IntegralUnit V 12 14) {d u : V} {A : V[X]} {t z : ResidueField V}
    (hd : d≠0) (hd0 : π d=0) (ht : c.θ=d*u) (hg : c.S^2-c.P=C d*A)
    (hu0 : π u=0) (hz : z≠0) (hA : A.map π=C z*base t)
    (hS : c.reduce.S=X^7*(X-1)^8*(X-C (t+1))) (hf : t^2-2*t+7=0) :
    ∃ a w r b v s : V,
      Local.block 6 a (a^2*w)∣c.P ∧ Small a w d ∧ Z7 a (a^2*w)=d*r ∧ π r= -z ∧
      taylor (-1) (Local.block 7 b (b^2*v))∣c.P-C c.θ ∧ Small b v d ∧
      Z8 b (b^2*v)=d*s ∧ π s=z := by
  let Z := X-C (t+1)
  let U := (X-1)^8*Z
  let W := X^7*Z
  have hl : c.S.map π=X^7*U := by
    change c.S.map π=_ at hS
    rw [hS,mul_assoc]
  have hr : c.reduce.S=(X-1)^8*W := by
    rw [hS,mul_comm (X^7),mul_assoc]
  obtain ⟨h0,h1⟩ := quadratic_units hf
  have hu : U.eval 0≠0 := by simp [U,Z];intro hh;apply h1;linear_combination -hh
  have hw : W.eval 1≠0 := by simp [W,Z,h0]
  have hm := monic_of_natDegree_le_of_coeff_eq_one 32 c.prog.degP c.prog.topP
  have hm' : (taylor 1 (c.P-C c.θ)).Monic := by
    rw [Monic,leadingCoeff_taylor]
    apply hm.sub_of_left
    apply degree_C_le.trans_lt
    rw [degree_eq_natDegree hm.ne_zero,natDegree_eq_of_le_of_coeff_ne_zero
      c.prog.degP (c.prog.topP.trans_ne one_ne_zero)]
    norm_num
  have hs : (taylor 1 c.S).map π=X^8*taylor 1 W := by
    change c.S.map π=(X-1)^8*W at hr
    rw [map_taylor,map_one,hr,taylor_mul,taylor_pow,map_sub,taylor_X,taylor_one,
      map_one,add_sub_cancel_right]
  have hw' : (taylor 1 W).eval 0≠0 := by
    simp [taylor_apply,eval_comp,hw]
  have hg' : (taylor 1 c.S)^2-taylor 1 (c.P-C c.θ)=C d*taylor 1 (A+C u) := by
    rw [← taylor_pow,← map_sub,show c.S^2-(c.P-C c.θ)=c.S^2-c.P+C c.θ by ring,hg,
      ht,map_mul,← mul_add,taylor_mul,taylor_C]
  have h7 : X^7∣A.map π-C (-z)*X^1*U^2 := by
    refine ⟨C z*base t*X^6,?_⟩
    have he : (X-1:(ResidueField V)[X])^16=(X-1)^3*(X^13-1) := by
      rw [show (16:ℕ)=3+13 by decide,pow_add,sub_pow_char (p:=13),one_pow]
    rw [hA,show U=(X-1)^8*Z from rfl,mul_pow,← pow_mul,show 8*2=16 by decide,
      he,base,map_neg]
    unfold Z
    ring
  have h8 : (X-1)^8∣A.map π-C z*(X-1)^3*W^2 := by
    refine ⟨-C z*base t*(X-1)^5,?_⟩
    have h13 : (X-1:(ResidueField V)[X])^13=X^13-1 := by
      rw [sub_pow_char (p:=13),one_pow]
    rw [hA,show (X-1)^8*(-C z*base t*(X-1)^5) = -C z*base t*(X-1)^13 by ring,
      h13,base]
    unfold W Z
    ring
  have h8' : X^8∣(taylor 1 (A+C u)).map π-C z*X^3*(taylor 1 W)^2 := by
    have hh := shift.mp h8
    simp only [map_sub,taylor_mul,taylor_pow,taylor_X,taylor_one,taylor_C,map_one,
      add_sub_cancel_right] at hh
    rw [map_taylor,map_one,Polynomial.map_add,Polynomial.map_C,hu0,map_zero,add_zero]
    exact hh
  obtain ⟨a,w,r,h1,h2,h3,h4⟩ := retain7 hd hd0 (neg_ne_zero.mpr hz) hm c.left hl hu hg h7
  obtain ⟨b,v,s,⟨Q,hQ⟩,h6,h7,h8⟩ := retain8 hd hd0 hz hm' (shift.mp c.right) hs hw' hg' h8'
  refine ⟨a,w,r,b,v,s,h1,h2,h3,h4,⟨taylor (-1) Q,?_⟩,h6,h7,h8⟩
  rw [← taylor_mul,← hQ,taylor_taylor,neg_add_cancel,taylor_zero]

end MF01.LastGate.ContactLift.Pair
