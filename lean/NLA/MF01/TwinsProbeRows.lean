import NLA.MF01.TwinsMovingProbe

/-! The same profile determines the first probe, the fourth and sixth
coefficients, and the two second jets of each of the three columns. -/
open Polynomial IsLocalRing
namespace MF01.LastGate.ContactLift.Ends.Twins
open Zoom
variable {V : ValuationSubring AlgClosureReal} {c : IntegralUnit V 12 14}
local notation "π" => residue V
variable {f : Frame c} {g : Blocks f} {r : Roots g}
variable {z : Chart r} {H j : ResidueField V} {I Z Q : V[X]} {w : V}
variable {b : ResidueField V}

variable {a s t k : V} {P U : V[X]} {x y v u : ResidueField V}
variable {J L R : V[X]}

structure ProbeRows (t : V) (F : V[X]) (x y : ResidueField V) : Prop where
  first : AtOrder t (firstProbe F) (y-x)
  fourth : AtOrder t (F.coeff 4) (6*x-5*y)
  sixth : AtOrder t (F.coeff 6) (x-y)
  left : AtOrder t (F.coeff 2) x
  right : AtOrder t ((taylor 1 F).coeff 2) y

lemma ValueJets.probe_rows (a : ValueJets Z t w L R)
    (hd : Z.natDegree≤6) (hs : π t=0) (hw : AtOrder t w 0)
    (hl : AtOrder t (Z.coeff 2) x) (hr : AtOrder t ((taylor 1 Z).coeff 2) y)
    (h6 : AtOrder t (Z.coeff 6) (x-y)) : ProbeRows t Z x y := by
  obtain ⟨p,hp,hp'⟩ := hl
  obtain ⟨q,hq,hq'⟩ := hr
  obtain ⟨s,hs₀,hs'⟩ := h6
  obtain ⟨m,hm,hm'⟩ := hw
  have l0 := a.left 0 (by decide)
  have l1 := a.left 1 (by decide)
  have r0 := a.right 0 (by decide)
  have r1 := a.right 1 (by decide)
  norm_num only [coeff_add,coeff_C,if_true,if_false,add_zero,Nat.reduceSub] at l0 l1 r0 r1
  obtain ⟨h5,h4,_⟩ := transverse_sums hd
  refine ⟨?_,?_,⟨_,hs₀,hs'⟩,⟨_,hp,hp'⟩,⟨_,hq,hq'⟩⟩
  · refine ⟨6*(t^2*(R.coeff 0-L.coeff 0)-m)-3*t*(L.coeff 1+R.coeff 1)-p+q,?_,?_⟩
    · rw [firstProbe,h5,l0,l1,eq_sub_of_add_eq r0,r1,hp,hq,hm];ring
    simp only [map_add,map_sub,map_mul,map_pow,map_ofNat,hs,hm',hp',hq'];ring
  refine ⟨3*s+15*(t^2*(L.coeff 0-R.coeff 0)+m)+8*t*L.coeff 1+7*t*R.coeff 1+
      3*p-2*q,?_,?_⟩
  · rw [l0,l1,eq_sub_of_add_eq r0,r1,hp,hq,hm,hs₀] at h4
    linear_combination h4
  simp only [map_add,map_sub,map_mul,map_pow,map_ofNat,hs,hm',hs',hp',hq'];ring

lemma EndJets.probe_rows (e : EndJets J t L R)
    (hd : J.natDegree≤6) (hs : π t=0) (hl : π (L.coeff 2)=x) (hr : π (R.coeff 2)=y)
    (h6 : AtOrder t (J.coeff 6) (x-y)) : ProbeRows t J x y := by
  have a : ValueJets J t 0 L R := ⟨e.left,by rw [map_zero,add_zero];exact e.right⟩
  exact a.probe_rows hd hs ⟨0,(mul_zero _).symm,map_zero _⟩
    ⟨_,by simpa using e.left 2 (by decide),hl⟩ ⟨_,by simpa using e.right 2 (by decide),hr⟩ h6

lemma ValueJets.last [CharP (ResidueField V) 13] (e : ValueJets Z t w L R)
    (hd : Z.natDegree≤6) (hs : π t=0) (hw : AtOrder t w 0)
    (hl : AtOrder t (Z.coeff 2) x) (hr : AtOrder t ((taylor 1 Z).coeff 2) (9*y^7))
    (h3 : AtOrder t (4*(taylor 1 Z).coeff 3) (7*y^7)) :
    AtOrder t (Z.coeff 6) (x-9*y^7) := by
  obtain ⟨p,hp,hp'⟩ := hl
  obtain ⟨q,hq,hq'⟩ := hr
  obtain ⟨r,hr,hr'⟩ := h3
  obtain ⟨m,hm,hm'⟩ := hw
  have l0 := e.left 0 (by decide)
  have l1 := e.left 1 (by decide)
  have r0 := e.right 0 (by decide)
  have r1 := e.right 1 (by decide)
  norm_num only [coeff_add,coeff_C,if_true,if_false,add_zero,Nat.reduceSub] at l0 l1 r0 r1
  apply AtOrder.scalar (a:=4) (y:=r-40*(t^2*(R.coeff 0-L.coeff 0)-m)+
      16*t*L.coeff 1+24*t*R.coeff 1+4*p-12*q)
  · rw [map_ofNat,show (4:ResidueField V)=2^2 by norm_num];exact pow_ne_zero _ two_unit13
  · rw [leading_from_right hd,l0,l1,eq_sub_of_add_eq r0,r1,hp,hq,hm]
    linear_combination hr
  simp only [map_add,map_sub,map_mul,map_pow,map_ofNat,hs,hm',hr',hp',hq']
  linear_combination -5*y^7*(Outer.thirteen (R:=ResidueField V))

end MF01.LastGate.ContactLift.Ends.Twins
