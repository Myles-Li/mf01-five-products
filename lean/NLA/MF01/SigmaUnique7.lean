import NLA.MF01.SigmaSlope7
import NLA.MF01.IntegralRoots

open IsLocalRing
namespace MF01.Whole7.PureChart
open Hermite19 (K)
variable {V : ValuationSubring K} [CharP (ResidueField V) 7]
local notation "π" => residue V

open Polynomial in
lemma y_root {a : ResidueField V} (ha : a^6=5) :
    ∃ Y : V, π Y=a ∧ Y^6=26 := by
  let M : V[X] := X^6-C 26
  have hm : M.Monic := monic_X_pow_sub_C _ (by decide : (6:ℕ)≠0)
  have hr : (M.map π).IsRoot a := by
    unfold M
    rw [Polynomial.map_sub,Polynomial.map_pow,Polynomial.map_X,Polynomial.map_C,
      map_ofNat,IsRoot,eval_sub,eval_pow,eval_X,eval_C,ha]
    linear_combination -3*(seven_zero (V:=V))
  obtain ⟨N,hN⟩ := dvd_iff_isRoot.mpr hr
  obtain ⟨Y,L,hY,hL,_⟩ := Hermite19.peel_root π hm hN
  refine ⟨Y,hY,?_⟩
  have he := congrArg (Polynomial.eval Y) hL
  simpa [M,sub_eq_zero] using he

lemma base_sigma {k : Bool} {a b c w s : V} (hw : π w=0) (hs : π s=0)
    (he : SEqs k ⟨w,a,b,c,s⟩) (hy : k=true → (π b)^6=5) :
    ∃ Y : V, Y^6=26 ∧ π a=0 ∧ π b=(if k then π Y else 0) ∧ π c=0 := by
  have h9 := congrArg π he.1
  have h19 := congrArg π he.2.2.2.1
  rw [outer_reduce hw hs,outer9,map_zero] at h9
  rw [outer_reduce hw hs,outer19,map_zero] at h19
  have ha : π a*4=0 := by simpa [eval,val,mA] using h9
  have hc : π c=0 := by simpa [eval,val,mC] using h19
  have ha' := (mul_eq_zero.mp ha).resolve_right Sat7.four_ne
  cases k with
  | false =>
    obtain ⟨Y,hY⟩ := ring_root (26:V) (by decide : 0<6)
    have h18 := congrArg π he.2.2.1
    rw [outer_reduce hw hs,outer18,map_zero] at h18
    exact ⟨Y,hY,ha',by simpa [eval,val,mB] using h18,hc⟩
  | true =>
    obtain ⟨Y,hY,h6⟩ := y_root (hy rfl)
    exact ⟨Y,h6,ha',hY.symm,hc⟩

lemma sigma_unique {k : Bool} {x y z a b c w s : V} (I : Ideal V) (hw : π w=0)
    (hs : π s=0) (h : SEqs k ⟨w,x,y,z,s⟩) (ha : π x=π a) (hb : π y=π b) (hc : π z=π c)
    (h9 : eval ⟨w,a,b,c,s⟩ (L9 k)∈I)
    (h18 : eval ⟨w,a,b,c,s⟩ (L18 k)∈I)
    (h19 : eval ⟨w,a,b,c,s⟩ (L19 k)∈I) :
    send (Ideal.Quotient.mk I) ⟨w,x,y,z,s⟩=send (Ideal.Quotient.mk I) ⟨w,a,b,c,s⟩ := by
  let p : Fin 3 → V := ![x,y,z]
  let q : Fin 3 → V := ![a,b,c]
  have he (i : Fin 3) : π (p i)=π (q i) := by
    fin_cases i
    · exact ha
    · exact hb
    · exact hc
  have hall : ∀ i, p i-q i ∈ I := by
    by_contra! hn
    obtain ⟨d,v,hI,_,hd,⟨i,hi⟩,hv⟩ := JetDifference.direction I he hn
    obtain ⟨v0,v1,v2⟩ := outer_trivial hw hs hd (hv 0) (hv 1) (hv 2) I hI h h9 h18 h19
    have hv0 : v=0 := by
      funext j
      fin_cases j
      · exact v0
      · exact v1
      · exact v2
    rw [hv0] at hi
    exact zero_ne_one hi
  rw [send,send,Terms19.Point.mk.injEq]
  exact ⟨rfl,Ideal.Quotient.eq.mpr (hall 0),Ideal.Quotient.eq.mpr (hall 1),
    Ideal.Quotient.eq.mpr (hall 2),rfl⟩

end MF01.Whole7.PureChart
