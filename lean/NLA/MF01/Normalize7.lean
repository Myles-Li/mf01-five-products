import NLA.MF01.Scale7
import Mathlib.Tactic.FinCases

/-! Choose an integral chart. Either retain the original scale, or
the two endpoints coalesce and one free coordinate is a unit. -/
open Polynomial IsLocalRing
namespace MF01.Hermite7
open Hermite19 (K emb)

private def wt (i : Fin 5) : ℕ := max 1 i.val

private noncomputable def param (a b c g : K) (i : Fin 5) : K :=
  match i.val with
  | 0 => 1
  | 1 => a
  | 2 => b
  | 3 => c
  | _ => g

lemma normalize (a b c g : K) :
    ∃ V : ValuationSubring K, CharP (ResidueField V) 7 ∧
    ∃ z r s t u : V, z ≠ 0 ∧
      (r:K)=a*z ∧ (s:K)=b*(z:K)^2 ∧ (t:K)=c*(z:K)^3 ∧ (u:K)=g*(z:K)^4 ∧
      (z = 1 ∨ residue V z = 0 ∧
        (residue V r = 1 ∨ residue V s = 1 ∨ residue V t = 1 ∨ residue V u = 1)) := by
  obtain ⟨V,hV,k,hk,y,hy,i,hi⟩ := valuation_chart (K:=K) (by decide : Nat.Prime 7)
    wt (fun j => by dsimp [wt]; omega) (param a b c g)
    ⟨0,show (1:K) ≠ 0 from one_ne_zero⟩
  have he : (y 0 : K) * k = 1 := by simpa only [show param a b c g 0 = 1 from rfl,show wt 0 = 1 from rfl,pow_one] using hy 0
  have hz : (y 0 : K) = k⁻¹ := eq_inv_of_mul_eq_one_left he
  have hr : (y 1:K) = a * (y 0:K) := by
    have hx : (y 1 : K) * k = a := by simpa only [show param a b c g 1 = a from rfl,show wt 1 = 1 from rfl,pow_one] using hy 1
    rw [hz,← div_eq_mul_inv]
    exact (eq_div_iff hk).mpr hx
  have hs : (y 2:K) = b * (y 0:K)^2 := by
    rw [hz,inv_pow,← div_eq_mul_inv]
    exact (eq_div_iff (pow_ne_zero 2 hk)).mpr (hy 2)
  have ht : (y 3:K) = c * (y 0:K)^3 := by
    rw [hz,inv_pow,← div_eq_mul_inv]
    exact (eq_div_iff (pow_ne_zero 3 hk)).mpr (hy 3)
  have hu : (y 4:K) = g * (y 0:K)^4 := by
    rw [hz,inv_pow,← div_eq_mul_inv]
    exact (eq_div_iff (pow_ne_zero 4 hk)).mpr (hy 4)
  refine ⟨V,hV,?_⟩
  by_cases h : residue V (y 0)=0
  · have hn : y 0 ≠ 0 := by intro h0; simp [h0] at he
    refine ⟨y 0,y 1,y 2,y 3,y 4,hn,hr,hs,ht,hu,.inr ⟨h,?_⟩⟩
    fin_cases i
    · exact (zero_ne_one (h.symm.trans hi)).elim
    · exact .inl hi
    · exact .inr (.inl hi)
    · exact .inr (.inr (.inl hi))
    · exact .inr (.inr (.inr hi))
  have hz' : IsUnit (y 0) := by
    by_contra hn
    exact h ((residue_eq_zero_iff _).mpr ((mem_maximalIdeal _).mpr hn))
  obtain ⟨w,hw⟩ := hz'.exists_right_inv
  have hh : (y 0:K) * (w:K) = 1 := by exact_mod_cast hw
  refine ⟨1,y 1*w,y 2*w^2,y 3*w^3,y 4*w^4,one_ne_zero,?_,?_,?_,?_,.inl rfl⟩
  · change (y 1:K)*w = a*1
    rw [hr,mul_assoc,hh]
  · change (y 2:K)*(w:K)^2 = b*1^2
    rw [hs,mul_assoc,← mul_pow,hh]
  · change (y 3:K)*(w:K)^3 = c*1^3
    rw [ht,mul_assoc,← mul_pow,hh]
  · change (y 4:K)*(w:K)^4 = g*1^4
    rw [hu,mul_assoc,← mul_pow,hh]

variable (V : ValuationSubring K) [CharP (ResidueField V) 7]

lemma two : IsUnit (2:V) := by
  by_contra h
  have he := (residue_eq_zero_iff (R:=V) (2:V)).mpr ((mem_maximalIdeal _).mpr h)
  rw [map_ofNat] at he
  have hn : (2:ResidueField V) ≠ 0 := by
    exact_mod_cast (show ((2:ℕ):ResidueField V) ≠ 0 from
      fun hz => (by decide : ¬ 7 ∣ 2) ((CharP.cast_eq_zero_iff _ 7 _).mp hz))
  exact hn he

lemma integral {P : V[X]} {S B L E : K[X]}
    (hs : Six (P.map V.subtype) S B L E) :
    ∃ s b l e : V[X], Six P s b l e := by
  have hc : CoeffIn V.toSubring (P.map V.subtype) := by
    intro i
    rw [coeff_map]
    exact (P.coeff i).property
  obtain ⟨u,hu⟩ := (two V).exists_right_inv
  have h2 : (2:K) * (u:K) = 1 := by
    have hm := congrArg V.subtype hu
    rwa [map_mul,map_ofNat,map_one] at hm
  have hi : (2:K)⁻¹ ∈ V.toSubring := by
    rw [inv_eq_of_mul_eq_one_right h2]
    exact u.property
  obtain ⟨p,s,b,l,e,h,he,_⟩ := hs.lift hc (by norm_num) hi
  have hp : p = P := Polynomial.map_injective V.subtype Subtype.val_injective he
  exact ⟨s,b,l,e,hp ▸ h⟩

structure Input (V : ValuationSubring K) where
  z : V
  r : V
  s : V
  t : V
  g : V
  S : V[X]
  B : V[X]
  L : V[X]
  E : V[X]
  hz : z ≠ 0
  hg : g ≠ 0
  chart : z = 1 ∨ residue V z = 0 ∧
    (residue V r = 1 ∨ residue V s = 1 ∨ residue V t = 1 ∨ residue V g = 1)
  rows : Six (X^21*cubic r s t*(X+C z)^8 + C g*H z) S B L E

theorem chart_of_candidate (h : Candidate 8 21) :
    ∃ U : ValuationSubring K, CharP (ResidueField U) 7 ∧ Nonempty (Input U) := by
  obtain ⟨D,S,B,L,E,g,hm,hd,hg,hs⟩ := decomposition h
  let a := emb (D.coeff 2)
  let b := emb (D.coeff 1)
  let c := emb (D.coeff 0)
  have he : D.map emb = cubic a b c := (congrArg (Polynomial.map emb)
    (cubic_repr hm hd)).trans (cubic_map emb _ _ _)
  have hK := hs.map emb
  rw [Polynomial.map_add,Polynomial.map_mul,Polynomial.map_mul,Polynomial.map_mul,
    Polynomial.map_pow,Polynomial.map_pow,Polynomial.map_add,Polynomial.map_X,
    Polynomial.map_one,Polynomial.map_C,H_map,map_one,he] at hK
  obtain ⟨U,hU,z,r,s,t,u,hz,hr,hs',ht,hu,hc⟩ := normalize a b c (emb g)
  have hgu : u ≠ 0 := by
    have hn : (u:K) ≠ 0 := by
      rw [hu]
      exact mul_ne_zero ((map_ne_zero emb).mpr hg)
        (pow_ne_zero 4 (show (z:K) ≠ 0 from fun he => hz (Subtype.ext he)))
    exact fun he => hn (by rw [he];rfl)
  obtain ⟨S',B',L',E',h'⟩ := scaled hK (z:K)
  have h'' : Six ((X^21*cubic r s t*(X+C z)^8+C u*H z).map U.subtype)
      S' B' L' E' := by
    rw [Polynomial.map_add,Polynomial.map_mul,Polynomial.map_mul,Polynomial.map_mul,
      Polynomial.map_pow,Polynomial.map_pow,Polynomial.map_add,Polynomial.map_X,
      Polynomial.map_C,Polynomial.map_C,H_map,cubic_map]
    rw [← hr,← hs',← ht,← hu] at h'
    exact h'
  obtain ⟨s',b',l',e',h'''⟩ := integral U h''
  exact ⟨U,hU,⟨⟨z,r,s,t,u,s',b',l',e',hz,hgu,hc,h'''⟩⟩⟩

end MF01.Hermite7
