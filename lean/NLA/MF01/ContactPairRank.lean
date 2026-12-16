import NLA.MF01.ContactPairStrong
import NLA.MF01.ContactSingleEval
import NLA.MF01.ContactPairCRT

/-! At the exceptional direction the first two columns still have
rank two. Thus the only possible gap is a multiple of the sextic. -/
open Polynomial
namespace MF01.LastGate.ContactLift.Pair
open Single CrossLift Digits13 Digits13.Form Single.Model
variable {F : Type*} [Field F] {t : F} {S B A N L E : F[X]}

lemma only_base {l e : Vec F[X]} (hc : Columns B (HL F) N l e)
    (hb : B.natDegree=8) (ha : Three (HL F) (base t) A)
    (ht : Tail S B A L E) (hn : (weight B l e).z≠0) :
    ∃ z, z≠0 ∧ A=C z*base t := by
  obtain ⟨x,y,z,hv,rfl⟩ := ha
  let w : Vec F := ⟨x,y,z⟩
  let l' : Vec F[X] := ⟨l.x,l.y,0⟩
  let e' : Vec F[X] := ⟨e.x,e.y,base t⟩
  have hd : Columns B (HL F) (base t) l' e' :=
    ⟨hc.1,hc.2.1,⟨by simp [l',e'],by simp [l'],degBase.trans (by decide)⟩⟩
  obtain ⟨hl,he⟩ := (hd.combine w).unique hb ht
  have hp : w.dot (l'.fmap (high B))=0 := by
    rw [read_high,hl,high,ht.skewL,sub_self]
  have hq : w.dot (e'.fmap (low B))=0 := by
    rw [read_low,he,low,ht.skewE,sub_self]
  have h0 : high B 0=0 := by simp [high]
  have h1 : low B (base t)=0 := by
    rw [low,coeff_eq_zero_of_natDegree_lt (degBase.trans_lt (by decide : 6<7)),
      coeff_eq_zero_of_natDegree_lt (degBase.trans_lt (by decide : 6<8)),mul_zero,sub_zero]
  simp only [w,l',e',Vec.dot,Vec.fmap,h0,h1,mul_zero,add_zero] at hp hq
  have hx : x=0 := by
    apply (mul_eq_zero.mp (show x*(weight B l e).z=0 from ?_)).resolve_right hn
    simp only [weight,Vec.cross,Vec.fmap]
    linear_combination low B e.y*hp-high B l.y*hq
  have hy : y=0 := by
    apply (mul_eq_zero.mp (show y*(weight B l e).z=0 from ?_)).resolve_right hn
    simp only [weight,Vec.cross,Vec.fmap]
    linear_combination high B l.x*hq-low B e.x*hp
  exact ⟨z,(hv.resolve_left (not_not.mpr hx)).resolve_left (not_not.mpr hy),by simp [hx,hy]⟩

variable [CharP F 13]

lemma weight_z (m : Model) (a b : F) :
    ev a b 0 m.v.z=(weight (poly a b m.b) (vals a b m.l) (vals a b m.e)).z := by
  have he : ev a b 0 2=2 := ev_num _ _ _ 2
  simp only [Model.v,Model.first,Model.second,Vec.cross,Vec.fmap,ev_mul,ev_sub,he,
    weight,vals,high,low,poly_coeff]

lemma rank (ht : t^2-2*t+7=0) :
    (weight (poly t 0 Strong.m.b) (vals t 0 Strong.m.l) (vals t 0 Strong.m.e)).z≠0 := by
  rw [← weight_z]
  intro hh
  have he : ev t 0 0 Strong.f=0 := by
    rw [Strong.f,ev_add,ev_sub,ev_pow,ev_X₁,ev_mul,ev_X₁,ev_num,ev_num,ht]
  have hs := Form.same t 0 0 Strong.rank
  rw [ev_add,ev_mul,hh,ev_mul,he,mul_zero,mul_zero,zero_add,ev_one] at hs
  exact zero_ne_one hs

end MF01.LastGate.ContactLift.Pair
