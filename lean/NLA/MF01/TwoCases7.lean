import NLA.MF01.UnitScale7

/-! A real candidate in the (8,21) group must give either a pure
quartic deformation or a deformation of a square, in residue characteristic 7. -/
open IsLocalRing
namespace MF01.Whole7
open Hermite19 (K)
variable {V : ValuationSubring K} [CharP (ResidueField V) 7]
local notation "π" => residue V

lemma square_case {z a b c d : V} (hz : z≠0) (h0 : π z=0)
    (hp : Zeros ⟨z,a,b,c,d⟩)
    (hs : (π a=0 ∧ π b≠0 ∧ π c=0 ∧ π d=2*(π b)^2) ∨
      (π a≠0 ∧ π b=3*(π a)^2 ∧ π c=4*(π a)^3 ∧ π d=2*(π a)^4)) : Square V := by
  obtain ⟨q,hq,hb,hsign⟩ := scale_choice (a:=a) (b:=b)
    (hs.imp (fun h => ⟨h.1,h.2.1⟩) (fun h => ⟨h.1,h.2.1⟩))
  obtain ⟨t,ht⟩ := (Hermite7.two V).exists_right_inv
  let u := t*(q*a)
  have hu : 2*u=q*a := by rw [show u=t*(q*a) from rfl,← mul_assoc,ht,one_mul]
  have hv : q^2*b=u^2+2 := by
    apply mul_left_cancel₀ (by norm_num : (4:V)≠0)
    linear_combination hb - (q*a+2*u)*hu
  let x := q^3*c-2*u
  let y := q^4*d-1
  have he : Zeros ⟨q*z,2*u,u^2+2,2*u+x,1+y⟩ := by
    have h := hp.stretch_by q
    unfold stretch at h
    rw [show 2*u+x=q^3*c by unfold x;ring,show 1+y=q^4*d by unfold y;ring,hu,← hv]
    exact h
  have h7 := seven_zero (V:=V)
  have h2 : (2:ResidueField V)≠0 := by
    exact_mod_cast (show ((2:ℕ):ResidueField V) ≠ 0 from fun h =>
      (by decide : ¬7 ∣ 2) ((CharP.cast_eq_zero_iff _ 7 _).mp h))
  have hr := congrArg π hu
  rw [map_mul π 2 u,map_ofNat,map_mul π q a] at hr
  refine ⟨_,_,_,_,mul_ne_zero hq hz,by simp [h0],?_,?_,?_,he⟩
  · rcases hs with h|h
    · rw [h.1,mul_zero] at hr
      exact .inl ((mul_eq_zero.mp hr).resolve_left h2)
    · right
      apply mul_left_cancel₀ h2
      rw [hr,hsign h.1]
      ring
  · unfold x
    rw [hu,map_sub,map_mul,map_pow,map_mul,sub_eq_zero]
    rcases hs with h|h
    · rw [h.2.2.1,h.1,mul_zero,mul_zero]
    · rw [h.2.2.1,show (π q)^3*(4*(π a)^3)=4*(π q*π a)^3 by ring,hsign h.1]
      linear_combination 36*h7
  · unfold y
    rw [map_sub,map_one,map_mul,map_pow,sub_eq_zero]
    rcases hs with h|h
    · have hr0 : π u=0 := by
        rw [h.1,mul_zero] at hr
        exact (mul_eq_zero.mp hr).resolve_left h2
      have hrb := congrArg π hv
      rw [map_mul,map_pow,map_add,map_pow,map_ofNat,hr0,zero_pow (by decide : 2≠0),
        zero_add] at hrb
      rw [h.2.2.2,show (π q)^4*(2*(π b)^2)=2*((π q)^2*π b)^2 by ring,hrb]
      linear_combination h7
    · rw [h.2.2.2,show (π q)^4*(2*(π a)^4)=2*(π q*π a)^4 by ring,hsign h.1]
      linear_combination 73*h7

theorem two_cases (h : Candidate 8 21) :
    ∃ U : ValuationSubring K, CharP (ResidueField U) 7 ∧ (Pure U ∨ Square U) := by
  obtain ⟨U,h7,y,hz,hs⟩ := Hermite7.three_shapes h
  obtain ⟨a,b,c,d,hp,ha,hb,hc,hd⟩ := centered y hz
  unfold Hermite7.Shapes at hs
  rw [← ha,← hb,← hc,← hd] at hs
  refine ⟨U,h7,?_⟩
  rcases hs with ⟨h1,h2,h3,h4⟩|hs
  · exact .inl (pure_case y.hz hz hp h1 h2 h3 h4)
  · exact .inr (square_case y.hz hz hp hs)

end MF01.Whole7
