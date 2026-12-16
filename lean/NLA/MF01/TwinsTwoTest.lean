import NLA.MF01.TwinsSixthSum

/-! Use two linear combinations of rows. The first two normalized columns
are independent and the last must reduce to a multiple of the middle one. -/
open Polynomial IsLocalRing
namespace MF01.LastGate.ContactLift.Ends.Twins
open Zoom
variable {V : ValuationSubring AlgClosureReal}
local notation "π" => residue V


variable {A E D Q : Row → V} {t : V} {a x y : ResidueField V}

lemma two_test [CharP (ResidueField V) 13] (ht : t≠0) (hs : π t=0)
    (h : Common A E Q 1 1)
    (ha : ∀ i, A i=t*D i) (hA : π (D .sixth)=0) (hD : π (testRow D)≠0)
    (he : AtOrder t (E .sixth) x) (hx : x≠0)
    (hy : AtOrder t (testRow E) y) (hy' : y≠0)
    {R : Row → V} (hq : ∀ i, Q i=t^3*R i)
    (hr : π (R .sixth)≠0) (hr' : π (testRow R)=0) : False := by
  obtain ⟨c,hc,hc'⟩ := he
  obtain ⟨d,hd,hd'⟩ := hy
  let M : Bool → V := fun i => if i then testRow D else D .sixth
  let N : Bool → V := fun i => if i then d else c
  let K : Bool → V := fun i => if i then testRow R else R .sixth
  have hn : Common M N K 1 (t^2) := by
    obtain ⟨u,v,hv,heq⟩ := h
    have h5 := heq .fifth
    have h6 := heq .sixth
    rw [ha,hq] at h5 h6
    refine ⟨u,v,hv,?_⟩
    intro i
    apply mul_left_cancel₀ ht
    rw [mul_zero]
    cases i
    · change t*(1*D .sixth*u^2-2*c*u*v+t^2*R .sixth*v^2)=0
      linear_combination h6+2*u*v*hc
    change t*(1*testRow D*u^2-2*d*u*v+t^2*testRow R*v^2)=0
    unfold testRow at hd ⊢
    linear_combination h5+4*h6+2*u*v*hd
  have hm : IsUnit (2*(M true*N false-M false*N true)) := by
    apply (residue_ne_zero_iff_isUnit _).mp
    change π (2*(testRow D*c-D .sixth*d))≠0
    rw [map_mul,map_ofNat,map_sub,map_mul,map_mul,hA,zero_mul,sub_zero,hc']
    exact mul_ne_zero two_unit13 (mul_ne_zero hD hx)
  obtain ⟨k,hk⟩ := hn.resolve one_ne_zero (pow_ne_zero _ ht) hm
  have he1 : π (testRow R)=2*π k*y := by
    change π (K true)=_
    rw [hk]
    simp only [N,if_true,map_sub,map_mul,map_pow,map_one,map_ofNat,hs,hd'];ring
  rw [hr'] at he1
  have hz := (mul_eq_zero.mp he1.symm).resolve_right hy'
  apply hr
  change π (K false)=_
  rw [hk]
  simp only [map_sub,map_mul,map_pow,map_one,map_ofNat,hs,hz];ring

end MF01.LastGate.ContactLift.Ends.Twins
