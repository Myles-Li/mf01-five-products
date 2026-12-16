import NLA.MF01.CubicLeading
import NLA.MF01.SurvivingPrograms

open Polynomial IsLocalRing
namespace MF01.Cubic19

open Hermite19

variable {V : ValuationSubring K} [CharP (ResidueField V) 19]

local notation "π" => residue V

lemma divide_small {n : ℕ} (hn : ¬19 ∣ n) {z : V} (hz : π z = 0) :
    ∃ u : V, π u=0 ∧ z=n*u := by
  have hn' : π (n:V) ≠ 0 := by rw [map_natCast];exact cast19_ne n hn
  obtain ⟨u,hu⟩ := ((unit_of_residue hn').dvd : (n:V) ∣ z)
  rw [hu,map_mul] at hz
  exact ⟨u,(mul_eq_zero.mp hz).resolve_left hn',hu⟩

lemma special_factor {M : V[X]} (hm : M.Monic) (he : M.map π = X^3*(X-1)) :
    ∃ u v w s : V, π u=0 ∧ π v=0 ∧ π w=0 ∧ π s=0 ∧
      M = factor u v w*((X-1)+8*C s) := by
  have he' : M.map π = (X-C 1)*X^3 := by rw [he,map_one,mul_comm]
  obtain ⟨z,L,hz,hM,hl,hL⟩ := peel_root π hm he'
  have hd := hl.natDegree_map π
  rw [hL,natDegree_X_pow] at hd
  have hv (i : ℕ) (hi : i < 3) : π (L.coeff i)=0 := by
    rw [← coeff_map,hL,coeff_X_pow,if_neg (by omega)]
  obtain ⟨u,hu,hu'⟩ := divide_small (n:=8) (by decide) (hv 2 (by decide))
  obtain ⟨v,hv,hv'⟩ := divide_small (n:=64) (by decide) (hv 1 (by decide))
  obtain ⟨w,hw,hw'⟩ := divide_small (n:=512) (by decide)
    (show π (L.coeff 0)=0 by rw [← coeff_map,hL,coeff_X_pow,if_neg (by decide)])
  obtain ⟨s,hs,hs'⟩ := divide_small (n:=8) (by decide) (z:=1-z) (by rw [map_sub,map_one,hz,sub_self])
  norm_num only [Nat.cast_ofNat] at hu' hv' hw' hs'
  have h3 : L.coeff 3 = 1 := by rw [hd,coeff_natDegree,hl.leadingCoeff]
  have hx : L = X^3 + C (8*u)*X^2 + C (64*v)*X+C (512*w) := by
    ext i
    rw [coeff_add,coeff_add,coeff_add,coeff_X_pow,coeff_C_mul_X_pow,coeff_C_mul_X,coeff_C]
    by_cases hi : i ≤ 3
    · have : i=0 ∨ i=1 ∨ i=2 ∨ i=3 := by omega
      rcases this with rfl|rfl|rfl|rfl <;> norm_num [hu',hv',hw',h3]
    · rw [coeff_eq_zero_of_natDegree_lt (by omega),if_neg (by omega),if_neg (by omega),
        if_neg (by omega),if_neg (by omega)]
      simp only [add_zero]
  refine ⟨u,v,w,s,hu,hv,hw,hs,?_⟩
  rw [hM,hx,factor,cubic,← map_ofNat C 8,← map_mul C 8 s,← hs',map_sub,map_one]
  simp only [map_mul C,map_ofNat C]
  ring

def Survivor (V : ValuationSubring K) : Prop :=
  ∃ (u v w s g d t0 t1 t2 t3 t4 t5 : V) (A S B L E : V[X]),
    residue V u=0 ∧ residue V v=0 ∧ residue V w=0 ∧ residue V s=0 ∧
    residue V g=0 ∧ g ≠ 0 ∧ A.map (residue V) = X^19 ∧
    Six (specialP A u v w s g) S B L E ∧ Layer u v w s g d t0 t1 t2 t3 t4 t5

theorem survivor (h : SpecialProgram V) : Survivor V := by
  obtain ⟨q,g,r,m,S,B,L,E,hq,_,hm,_,he,hgn,hg,h⟩ := h
  obtain ⟨u,v,w,s,hu,hv,hw,hs,hM⟩ := special_factor hm he
  rw [hM,← mul_assoc] at h
  have hA := endpoint_residue π hq r
  obtain ⟨d,t0,t1,t2,t3,t4,t5,hl⟩ := get_layer hu hv hw hs hg hgn hA h
  exact ⟨u,v,w,s,g,d,t0,t1,t2,t3,t4,t5,endpoint q r,S,B,L,E,hu,hv,hw,hs,hg,hgn,hA,h,hl⟩

end MF01.Cubic19
