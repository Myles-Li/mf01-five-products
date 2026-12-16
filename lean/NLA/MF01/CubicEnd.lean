import NLA.MF01.CubicSecond

/-! The separated cubic direction contradicts the fourth-root obstruction. -/

open Polynomial IsLocalRing
namespace MF01.Cubic19
open Hermite19

lemma final_contradiction {F : Type*} [Field F] [CharP F 19] {x y z : F} (hz : z ≠ 0)
    (h7 : 7*(-786432*x*z^2 + (-786432)*y^2*z)=10*(-16777216*z^3))
    (h8 : 7*(-6291456*y*z^2)=4*(-16777216*z^3))
    (h4 : (-768*x*z + (-384)*y^2)*(-1)+(-6144*y*z)*5+(-24576*z^2)*(-10)=0) :
    False := by
  have hn : (19:F)=0 := by exact_mod_cast CharP.cast_eq_zero F 19
  have h2 : (2:F) ≠ 0 := by exact_mod_cast (cast19_ne (F:=F) 2 (by decide))
  have h3 : (3:F) ≠ 0 := by exact_mod_cast (cast19_ne (F:=F) 3 (by decide))
  have hy : y = -(3*z) := by
    have hh : 3*(y+3*z)*z^2=0 := by
      linear_combination h8 + (2317905*y*z^2-3532045*z^3)*hn
    exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp
      ((mul_eq_zero.mp hh).resolve_right (pow_ne_zero 2 hz))).resolve_left h3)
  rw [hy] at h7 h4
  have hx : x = -(12*z) := by
    have hh : (-2)*(x+12*z)*z^2=0 := by
      linear_combination h7 + (289738*x*z^2-6222472*z^3)*hn
    exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp
      ((mul_eq_zero.mp hh).resolve_right (pow_ne_zero 2 hz))).resolve_left (neg_ne_zero.mpr h2))
  rw [hx] at h4
  apply mul_ne_zero h2 (pow_ne_zero 2 hz)
  linear_combination h4 - 17482*z^2*hn

variable {V : ValuationSubring K}
local notation "π" => residue V
variable {u v w s g d t0 t1 t2 t3 t4 t5 t U W z : V}

lemma Layer.finish [CharP (ResidueField V) 19] (l : Layer u v w s g d t0 t1 t2 t3 t4 t5)
    (hs : π s=0) (ht : t ≠ 0) (hp : π t=0)
    (hx : u=t^3*U) (hy : v=t^3*W) (hz : w=t^3*z) (hz' : π z ≠ 0)
    (hd : t^9 ∣ d) (hlow : ∃ q, low u v w s=t^6*q ∧ π q=0) : False := by
  obtain ⟨k,hk⟩ := hd
  have e0 := l.p0
  have e1 := l.p1
  have e2 := l.p2
  rw [hx,hy,hz,scale_b7,← pow_mul,hk,mul_assoc] at e0
  rw [hx,hy,hz,scale_b8,← pow_mul,hk,mul_assoc] at e1
  rw [hx,hy,hz,scale_b9,← pow_mul,hk,mul_assoc] at e2
  have hn := pow_ne_zero 9 ht
  have k0 := mul_left_cancel₀ hn e0
  have k1 := mul_left_cancel₀ hn e1
  have k2 := mul_left_cancel₀ hn e2
  have p7 : 7*π (normalized_b7 (t^3) U W z)=10*π (normalized_b9 (t^3) U W z) := by
    rw [k0,k2,map_mul,map_mul,mul_left_comm 7,l.ratio0,mul_left_comm]
  have p8 : 7*π (normalized_b8 (t^3) U W z)=4*π (normalized_b9 (t^3) U W z) := by
    rw [k1,k2,map_mul,map_mul,mul_left_comm 7,l.ratio1,mul_left_comm]
  obtain ⟨q,hq,hq'⟩ := hlow
  rw [low,hx,hy,hz,scale_f4,scale_f5,scale_f6] at hq
  have he :
      normalized_f4 (t^3) U W z*(back s).coeff 0 +
      normalized_f5 (t^3) U W z*(back s).coeff 1 +
      normalized_f6 (t^3) U W z*(back s).coeff 2 = q := by
    apply mul_left_cancel₀ (pow_ne_zero 6 ht)
    linear_combination hq
  have p4 := congrArg π he
  obtain ⟨b0,b1,b2⟩ := back_residues π hs
  apply final_contradiction (x:=π U) (y:=π W) hz'
  · simpa [normalized_b7,normalized_b9,hp,map_ofNat] using p7
  · simpa [normalized_b8,normalized_b9,hp,map_ofNat] using p8
  · simpa [normalized_f4,normalized_f5,normalized_f6,hp,map_ofNat,hq',b0,b1,b2] using p4

theorem no_survivor [CharP (ResidueField V) 19] (h : Survivor V) : False := by
  obtain ⟨u,v,w,s,g,d,t0,t1,t2,t3,t4,t5,A,S,B,L,E,hu,hv,hw,hs,_,_,_,h,l⟩ := h
  obtain ⟨t,x,y,z,ht,hp,hx,hy,hz,hn⟩ := common_scale hu hv hw l.nz9
  have hlow := l.low_small hu hv hw hs h hp hx hy hz
  have hf := low_initial hs ht hp hx hy hz hlow
  obtain ⟨U,W,hU,hW,hz'⟩ := l.improve ht hp hx hy hz hn hf
  exact l.finish hs ht hp hU hW hz hz' (l.divides hx hy hz) hlow

theorem no_special [CharP (ResidueField V) 19] (h : SpecialProgram V) : False :=
  no_survivor (survivor h)

end MF01.Cubic19

namespace MF01.Hermite19

/-- Any genuine (9,19) candidate forces a nonzero endpoint distance
in the valuation ring whose residue is zero. All separated residue
directions have been excluded, including the triple root. -/
theorem collision_only (hc : Candidate 9 19) :
    ∃ V : ValuationSubring K, CharP (ResidueField V) 19 ∧ CollisionProgram V := by
  obtain ⟨V,hp,h⟩ := surviving_programs hc
  let _ : CharP (ResidueField V) 19 := hp
  exact ⟨V,hp,h.resolve_right Cubic19.no_special⟩

end MF01.Hermite19
