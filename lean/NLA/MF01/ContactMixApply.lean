import NLA.MF01.ContactMixCheck

/-! The second layer cannot satisfy both endpoint congruences
and give a nonzero leading gap. -/
open Polynomial IsLocalRing
namespace MF01.LastGate.ContactLift.Pair
open Single Single.Model CrossLift Mixed Digits13 Digits13.Form
variable {F : Type*} [Field F] {t z u : F} {A P B N L E S D : F[X]}

lemma proportional_L {l e : Vec F[X]} (hc : Columns B (HL F) N l e)
    (hb : B.natDegree=8) (ha : Three (HL F) N A)
    (ht : TailSpace B L E) (he : A=B*L+E) :
    ∃ v : F, (weight B l e).mix l=C v*L := by
  obtain ⟨x,y,z,hn,rfl⟩ := ha
  let w : Vec F := ⟨x,y,z⟩
  have hs := hc.combine w
  have hl : w.mix l=L := by
    apply sub_eq_zero.mp
    apply positive_unique hb
    · rw [coeff_sub,hs.zero,ht.zeroL,sub_zero]
    have he' : w.mix ⟨J F,HL F,N⟩=B*L+E := he
    rw [mul_sub,show B*w.mix l-B*L=E-w.mix e by linear_combination he'-hs.quot]
    exact (natDegree_sub_le _ _).trans (max_le ht.degE hs.low)
  have he' : w.mix e=E := by
    have he' : w.mix ⟨J F,HL F,N⟩=B*L+E := he
    rw [hs.quot,hl] at he'
    exact add_left_cancel he'
  have hp : w.dot (l.fmap (high B))=0 := by
    rw [read_high,hl,high,ht.skewL,sub_self]
  have hq : w.dot (e.fmap (low B))=0 := by
    rw [read_low,he',low,ht.skewE,sub_self]
  obtain ⟨v,hv⟩ := w.proportional _ _ hn hp hq
  exact ⟨v,by rw [weight,hv,Vec.mix_mul,hl]⟩

lemma cancel_num {x y v : F} (hz : z≠0) (h : 1*z*x*(z*1*y)=0) :
    x*(1*v^2*y)=0 := by
  apply mul_left_cancel₀ (pow_ne_zero 2 hz)
  linear_combination v^2*h

lemma minor_cancel {v : F} {Q : F[X]} (hz : z≠0)
    (hq : Q=(C v*L)^2)
    (h : Mixed.minor B (B^2-S) (C z*base t)*Mixed.minor B (C z*base t) (L^2)=0) :
    Mixed.minor B (B^2-S) (base t)*Mixed.minor B (base t) Q=0 := by
  have he : Mixed.minor B (B^2-S) (C z*base t)=1*z*Mixed.minor B (B^2-S) (base t) := by
    have haux := minor_scale (B:=B) (E:=B^2-S) (Q:=base t) 1 z
    simp only [map_one,one_mul] at haux ⊢
    exact haux
  have he' : Mixed.minor B (C z*base t) (L^2)=z*1*Mixed.minor B (base t) (L^2) := by
    have haux := minor_scale (B:=B) (E:=base t) (Q:=L^2) z 1
    simp only [map_one,one_mul,mul_one] at haux ⊢
    exact haux
  have he'' : Mixed.minor B (base t) Q=1*v^2*Mixed.minor B (base t) (L^2) := by
    rw [hq,mul_pow,← map_pow C v]
    have haux := minor_scale (B:=B) (E:=base t) (Q:=L^2) 1 (v^2)
    simp only [map_one,one_mul] at haux ⊢
    exact haux
  rw [he,he'] at h
  rw [he'']
  exact cancel_num hz h

variable [CharP F 13]

lemma third (ha : A.natDegree≤12) (hn : A≠0)
    (hl : X^5∣A) (hr : (X-1)^7∣A+C u-C z*base t) :
    Three (HL F) (Wplus t) A := by
  apply combine (c:=z) (u:=u) degHL ha degV hn
  have hx : X^5∣A-C 0*base t := by simpa using hl
  simpa [HL] using (interpolate (by decide) hx hr V0 V1)

lemma strong_zero (t : F) : Wplus t=poly t 0 Strong.m.n := by
  have hr : Assign t (0:F) (((X₃*(X₃-1)^3*(X₃-(X₁+1))^2)*X₃^4*(15-24*X₃+10*X₃^2))-20*X₃^5*(X₃-1)^6*X₁*(X₁-2*(X₃-1))+X₂*(X₃*(X₃-1)^3*(X₃-(X₁+1))^2))
        (Wplus t+C 0*base t) := by
      simp only [Assign,Wplus,W,base,map_sub,map_mul,map_add,map_pow,map_one,map_ofNat,
        ev_mul,ev_pow,ev_sub,ev_add,ev_num _ _ _ 15,ev_num _ _ _ 24,ev_num _ _ _ 10,
        ev_num _ _ _ 20,ev_num _ _ _ 2,ev_X₁,ev_X₂,ev_X₃,ev_one]
  simpa only [map_zero,zero_mul,add_zero] using Double.no_div Strong.correct rfl hr

theorem mixed_false {L' E' : F[X]} (hp : Six P S B L E)
    (he : S=T F*D) (hd : D=X*(X-1)*(X-C (t+1))) (ht : t^2-2*t+7=0)
    (ha : Three (HL F) (Wplus t) A) (hs : TailSpace B L' E') (h : A=B*L'+E')
    (hz : z≠0) (hr : Mixed.minor B (B^2-S) (C z*base t)*Mixed.minor B (C z*base t) (L'^2)=0) :
    False := by
  have h0 := s_model he hd 0
  have hb := Strong.correct.octic t 0 h0 hp
  have hn := natDegree_eq_of_le_of_coeff_ne_zero hp.degB (hp.topB.trans_ne one_ne_zero)
  rw [hb] at hn hs h hr
  have hk : poly t 0 Strong.m.b^2-S=poly t 0 Strong.m.k := by
    rw [Strong.correct.read_k t 0 h0,add_sub_cancel_left]
  have hN : Wplus t=poly t 0 Strong.m.n := strong_zero t
  rw [hN] at ha
  obtain ⟨v,hv⟩ := proportional_L (Strong.correct.columns t 0 (hl_model t 0)) hn ha hs h
  rw [mixed t 0 Strong.m Strong.m.l Strong.m.sumL Strong.correct.comL] at hv
  obtain ⟨_,_,hq⟩ := Strong.correct.square
  have hq' : poly t 0 Strong.m.q=(C v*L')^2 := by rw [← hv,stk_pow t 0 hq]
  apply Strong.nonzero ht
  rw [← hk]
  exact minor_cancel hz hq' hr

end MF01.LastGate.ContactLift.Pair
