import NLA.MF01.TwinsPlaneSquare

/-! The first functional on the two outside columns. -/
open Polynomial IsLocalRing
namespace MF01.LastGate.ContactLift.Ends.Twins
open Zoom
variable {V : ValuationSubring AlgClosureReal} {c : IntegralUnit V 12 14}
local notation "π" => residue V
variable {f : Frame c} {g : Blocks f} {r : Roots g}
variable {z : Chart r} {H j : ResidueField V} {I Z Q : V[X]} {w : V}
variable {b : ResidueField V}

lemma phi_map (B D : V[X]) :
    π (phiRow (project B D))=phiRow (project (B.map π) (D.map π)) := by
  simp only [phiRow,map_add,map_mul,map_ofNat,Quarter.project_map]

section
variable {F : Type*} [Field F] {B D R : F[X]} {x y : F}

lemma phi_outer (hb : B=X^4*(X-1)^4) (hd : D= -C x*X^2*(X-1)^3)
    (hr : R=C (2*y)*X^2*(X-1)^4) :
    phiRow (project B D)= -3*x ∧ phiRow (project B R)= -8*y := by
  have hD : D.natDegree≤5 := by rw [hd];compute_degree
  have hR : R.natDegree≤6 := by rw [hr];compute_degree
  have eD : rem8 B D=D := by
    rw [rem8,coeff_eq_zero_of_natDegree_lt (hD.trans_lt (by decide : 5<8)),map_zero,
      zero_mul,sub_zero]
  have eR : rem8 B R=R := by
    rw [rem8,coeff_eq_zero_of_natDegree_lt (hR.trans_lt (by decide : 6<8)),map_zero,
      zero_mul,sub_zero]
  have h7 : B.coeff 7= -4 := by
    rw [hb,mul_comm,coeff_mul_X_pow _ 4 3,
      show (X-1:F[X])=X+C (-1) by simp [sub_eq_add_neg],coeff_X_add_C_pow]
    norm_num [Nat.choose]
  rw [mul_assoc,mul_comm (X^2),neg_mul] at hd
  rw [mul_assoc,mul_comm (X^2)] at hr
  simp only [phiRow,project,eD,eR,h7]
  simp only [hd,hr,coeff_neg,coeff_C_mul,
    coeff_mul_X_pow _ 2 4,coeff_mul_X_pow _ 2 3,coeff_mul_X_pow _ 2 2,coeff_mul_X_pow _ 2 1,
    show (X-1:F[X])=X+C (-1) by simp [sub_eq_add_neg],coeff_X_add_C_pow]
  constructor <;> norm_num [Nat.choose] <;> ring
end

lemma plane_contradiction [CharP (ResidueField V) 13]
    {A E Q D R : Row → V} {t h : V} (ht : t≠0) (hh : h≠0) (hs : π h=0)
    (a : Common A E Q 1 1) (ha : ∀ i, A i=t*D i) (hD : π (phiRow D)≠0)
    (he : AtOrder t (phiRow E) 0) (hf : AtOrder t (psiRow E) b) (hb : b≠0)
    (hq : ∀ i, Q i=t*h*R i) (hR : π (phiRow R)≠0) : False := by
  obtain ⟨c,hc,hc'⟩ := he
  obtain ⟨d,hd,hd'⟩ := hf
  let M : Bool → V := fun i => if i then phiRow D else psiRow D
  let N : Bool → V := fun i => if i then c else d
  let K : Bool → V := fun i => if i then phiRow R else psiRow R
  have hn : Common M N K 1 h := by
    obtain ⟨u,v,hv,heq⟩ := a
    have h5 := heq .fifth
    have h6 := heq .sixth
    have h3 := heq .skew
    rw [ha,hq] at h5 h6 h3
    refine ⟨u,v,hv,?_⟩
    intro i
    apply mul_left_cancel₀ ht
    rw [mul_zero]
    cases i
    · change t*(1*psiRow D*u^2-2*d*u*v+h*psiRow R*v^2)=0
      unfold psiRow at hd ⊢
      linear_combination 12*h6+5*h5+2*u*v*hd
    change t*(1*phiRow D*u^2-2*c*u*v+h*phiRow R*v^2)=0
    unfold phiRow at hc ⊢
    linear_combination 24*h6+15*h5+2*h3+2*u*v*hc
  have hm : IsUnit (2*(M true*N false-M false*N true)) := by
    apply (residue_ne_zero_iff_isUnit _).mp
    change π (2*(phiRow D*d-psiRow D*c))≠0
    rw [map_mul,map_ofNat,map_sub,map_mul,map_mul,hc',mul_zero,sub_zero,hd']
    exact mul_ne_zero two_unit13 (mul_ne_zero hD hb)
  obtain ⟨k,hk⟩ := hn.resolve one_ne_zero hh hm
  apply hR
  change π (K true)=_
  rw [hk]
  simp [N,hs,hc']

end MF01.LastGate.ContactLift.Ends.Twins
