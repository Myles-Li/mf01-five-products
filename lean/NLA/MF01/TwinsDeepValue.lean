import NLA.MF01.TwinsValueJets

/-! The transverse reading forces the endpoint value one order later
and supplies the divisibility needed for the sixth row. -/
open Polynomial IsLocalRing
namespace MF01.LastGate.ContactLift.Ends.Twins
open Zoom
variable {V : ValuationSubring AlgClosureReal} {c : IntegralUnit V 12 14}
local notation "π" => residue V
variable {f : Frame c} {g : Blocks f} {r : Roots g}
variable {z : Chart r} {H j : ResidueField V} {I Z Q : V[X]} {w : V}
variable {b : ResidueField V}

variable {L R B : V[X]} {t l k : V}

lemma ValueJets.late [CharP (ResidueField V) 13] (a : ValueJets Z t w L R)
    (hd : Z.natDegree≤6) (ht : π t=0) (hl : l= -1+t*k) (hb : B.coeff 7=4*l)
    (hw : π w=0) (he : AtOrder t (transverse l (project B Z)) 0) :
    AtOrder t w 0 ∧ t∣tilt l (project B Z) .fifth := by
  obtain ⟨h5,h4,_⟩ := transverse_sums hd
  obtain ⟨hf,hg⟩ := transverse_formula hd hb
  have r0 := a.right 0 (by decide)
  have r1 := a.right 1 (by decide)
  have r2 := a.right 2 (by decide)
  norm_num only [coeff_add,coeff_C,if_true,if_false,add_zero,Nat.reduceSub,pow_one] at r0 r1 r2
  rw [a.left 0 (by decide),a.left 1 (by decide),a.left 2 (by decide),
    eq_sub_of_add_eq r0,r1,r2] at h4 h5
  have hz : π (Z.coeff 4-3*Z.coeff 6)=0 := by
    rw [h4]
    norm_num [ht,hw]
  obtain ⟨u,hu,hu'⟩ := he
  rw [hg,a.left 0 (by decide),a.left 1 (by decide),eq_sub_of_add_eq r0,r1,hl] at hu
  norm_num only [Nat.reduceSub,pow_one] at hu h5
  let M := u-4*t^2*(L.coeff 0-R.coeff 0)-2*t*(L.coeff 1+R.coeff 1)+
    4*k*(Z.coeff 4-3*Z.coeff 6)-10*t*k^2*(-1+t*k-2)*Z.coeff 6
  have hv : AtOrder t w 0 := by
    refine AtOrder.scalar (a:=4) (y:=M) ?_ ?_ ?_
    · rw [map_ofNat,show (4:ResidueField V)=2^2 by norm_num];exact pow_ne_zero _ two_unit13
    · unfold M;linear_combination hu
    have hd' : π (Z.coeff 4)-π 3*π (Z.coeff 6)=0 := by rwa [map_sub,map_mul] at hz
    simp only [M,map_sub,map_add,map_mul,map_pow,hd',ht,hu'];ring
  refine ⟨hv,?_⟩
  obtain ⟨v,hv,_⟩ := hv
  rw [hf,h5,hl,hv]
  exact ⟨6*(t^2*(R.coeff 0-L.coeff 0)-v)-3*t*(L.coeff 1+R.coeff 1)-
    L.coeff 2+R.coeff 2-3*k*Z.coeff 6,by ring⟩

end MF01.LastGate.ContactLift.Ends.Twins
