import NLA.MF01.JetGroups7

/-! Neither of the two square residue types can occur. -/
open IsLocalRing
namespace MF01.Whole7
open Hermite19 (K)
open Jet
variable {V : ValuationSubring K} [CharP (ResidueField V) 7]
local notation "π" => residue V

lemma no_residual {z u : V} (h : Residual (reduce z z) (reduce z u))
    (hn : z≠0) (hz : π z=0) (hu : π u=0 ∨ π u=2) : False := by
  rcases hu with hu|hu
  · obtain ⟨a,b,c,d,ha,hb,_,_,hF⟩ := lift_e9 h hn hz hu
    obtain ⟨e,f,g,p,q,r,he,hf,hg,_,_,hG⟩ := lift_e19 h hn hz hu
    obtain ⟨l,m,n,s,t,v,hl,_,hn',_,_,_,hH⟩ := lift_e21 h hn hz hu
    obtain ⟨x,w,i,j,y,k,_,hw,_,_,hy,hk,hK⟩ := lift_e25 h hn hz hu
    refine Square7.no_even (h:=(7:V)) ?_ hn hz hu
    exact ⟨a,b,c,d,e,f,g,l,m,n,p,q,r,s,t,v,w,x,y,k,i,j,
      ha,hb,he,hf,hg,hl,hn',hw,hk,hy,hF,by linear_combination hG,hH,hK⟩
  · obtain ⟨a,b,c,ha,hb,hc,hG⟩ := lift_s19 h hn hz hu
    obtain ⟨d,e,f,hd,he,hf,hH⟩ := lift_s21 h hn hz hu
    obtain ⟨g,i,j,hg,hi,hj,hK⟩ := lift_s25 h hn hz hu
    exact Square7.no_shifted (z:=z)
      ⟨a,b,c,d,e,f,g,i,j,ha,hb,hc,hd,he,hf,hg,hi,hj,hG,hH,hK⟩ (by norm_num : (7:V)≠0)

theorem no_square : ¬Square V := by
  rintro ⟨z,u,x,y,hn,hz,hu,hx,hy,hp⟩
  have hs : IsUnit (scale:V) := by
    rw [← residue_ne_zero_iff_isUnit,scale,Int.cast_ofNat,map_ofNat]
    exact_mod_cast (show ((10656360:ℕ):ResidueField V) ≠ 0 from fun h =>
      (by decide : ¬7 ∣ 10656360) ((CharP.cast_eq_zero_iff _ 7 _).mp h))
  obtain ⟨v,hv⟩ := hs.exists_right_inv
  let w := v*z
  have hw : scale*w=z := by rw [show w=v*z from rfl,← mul_assoc,hv,one_mul]
  have h0 : π w=0 := by simp [w,hz]
  have h1 : w≠0 := fun he => hn (by rw [← hw,he,mul_zero])
  have h2 : (Ideal.Quotient.mk (ideal23 w) w)^23=0 := by
    rw [← map_pow,Ideal.Quotient.eq_zero_iff_mem,ideal23,Ideal.mem_span_singleton]
  have h3 : Zeros (squarePt (scale*w) u x y) := by rw [hw];exact hp
  exact no_residual (residual_quotient _ h0 hu hx hy h3 h2) h1 h0 hu

theorem only_pure (h : Candidate 8 21) :
    ∃ U : ValuationSubring K, CharP (ResidueField U) 7 ∧ Pure U := by
  obtain ⟨U,h7,hs⟩ := two_cases h
  exact ⟨U,h7,hs.resolve_right no_square⟩

end MF01.Whole7
