import NLA.MF01.ContactJoint
import NLA.MF01.ContactOrders
import NLA.MF01.ContactPencil

/-! Translate the right endpoint of a single integral program to
zero, while keeping the original scale. -/
open Polynomial IsLocalRing
namespace MF01.LastGate.ContactLift
namespace Local

lemma shift {R : Type*} [CommRing R] {P : R[X]} {n : ℕ} :
    (X-1)^n∣P ↔ X^n∣taylor 1 P := by
  constructor
  · rintro ⟨W,rfl⟩
    exact ⟨taylor 1 W,by rw [taylor_mul,taylor_pow,map_sub,taylor_X,taylor_one,
      map_one,add_sub_cancel_right]⟩
  rintro ⟨W,hw⟩
  have he := congrArg (taylor (-1:R)) hw
  rw [taylor_taylor,neg_add_cancel,taylor_zero,taylor_mul,taylor_pow,taylor_X,
    map_neg,map_one,← sub_eq_add_neg] at he
  exact ⟨_,he⟩

variable {V : ValuationSubring AlgClosureReal} [CharP (ResidueField V) 13]
local notation "π" => residue V

theorem both (c : IntegralUnit V 12 14)
    {d u : V} {A : V[X]} {U W : (ResidueField V)[X]}
    (hd : d≠0) (hz : π d=0) (ht : c.θ=d*u) (hg : c.S^2-c.P=C d*A)
    (h : Jet c.reduce.S c.reduce.B (A.map π) (π u))
    (hl : c.reduce.S=X^7*U) (hr : c.reduce.S=(X-1)^8*W)
    (hu : U.eval 0≠0) (hw : W.eval 1≠0) :
    (∃ x, X^5∣A.map π-C x*X^1*U^2) ∧
    (∃ y, (X-1)^6∣A.map π+C (π u)-C y*(X-1)^3*W^2) ∧
    (X^5∣A.map π ∨ (X-1)^6∣A.map π+C (π u) ∨
      ∃ y, (X-1)^7∣A.map π+C (π u)-C y*(X-1)^3*W^2) := by
  have hx := one_term (s:=7) (d:=11) (A:=A.map π) hu
    (by rw [map_zero,sub_zero,← hl];exact h.left) (by decide) (by decide) (by decide) (by decide)
  have hy := one_term (s:=8) (d:=13) (A:=A.map π+C (π u)) hw
    (by rw [map_one,← hr];exact h.right) (by decide) (by decide) (by decide) (by decide)
  rw [map_zero,sub_zero] at hx
  rw [map_one] at hy
  refine ⟨hx,hy,?_⟩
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
  have hy' : ∃ y, X^6∣(taylor 1 (A+C u)).map π-C y*X^3*(taylor 1 W)^2 := by
    obtain ⟨y,hy⟩ := hy
    have he := shift.mp (show (X-1)^6∣A.map π+C (π u)-C y*(X-1)^3*W^2 from hy)
    simp only [map_sub,map_add,taylor_mul,taylor_pow,taylor_X,taylor_one,taylor_C,map_one,
      add_sub_cancel_right] at he
    exact ⟨y,by rw [map_taylor,map_one,Polynomial.map_add,Polynomial.map_C,map_add,taylor_C];exact he⟩
  rcases joint hd hz hm c.left hl hu hg hm' (shift.mp c.right) hs hw' hg' hx hy' with
    he|he|⟨y,he⟩
  · exact .inl he
  · rw [map_taylor,map_one,Polynomial.map_add,Polynomial.map_C] at he
    exact .inr (.inl (shift.mpr he))
  right;right
  refine ⟨y,shift.mpr ?_⟩
  rw [map_taylor,map_one,Polynomial.map_add,Polynomial.map_C] at he
  simp only [map_sub,taylor_mul,taylor_pow,taylor_X,taylor_one,taylor_C,map_one,
    add_sub_cancel_right]
  exact he

end Local
end MF01.LastGate.ContactLift
