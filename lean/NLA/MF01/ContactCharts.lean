import NLA.MF01.ContactLocal7
import NLA.MF01.ContactLocal8

/-! A divisibility comparison shared by the order-12 and order-14
ends. The conclusion is phrased in the valuation ring itself. -/
open IsLocalRing
namespace MF01.LastGate.ContactLift.Local
variable {K : Type*} [Field K] {V : ValuationSubring K}
local notation "π" => residue V
variable {a b d l m z : V}

lemma reverse (h : ¬a^2∣b) : ∃ r : V, a^2=b*r ∧ π r=0 := by
  obtain ⟨r,hr⟩ := ((PreValuationRing.iff_dvd_total.mp
    (inferInstance : PreValuationRing V)).total (a^2) b).resolve_left h
  refine ⟨r,hr,?_⟩
  by_contra hn
  obtain ⟨x,hx⟩ := ((residue_ne_zero_iff_isUnit r).mp hn).exists_right_inv
  exact h ⟨x,by rw [hr,mul_assoc,hx,mul_one]⟩

lemma reverse_false {x y : V} {n : ℕ} (hd : d≠0) (ha : π a=0) (hz : π z≠0)
    (hn : π x≠0) (hh : b^n*x=d*l) (he : b^6*a*y=d*z) (hl : n≤6) : False := by
  obtain ⟨v,hv⟩ := ((residue_ne_zero_iff_isUnit x).mp hn).exists_right_inv
  have h1 : d∣b^n := ⟨l*v,by rw [← mul_assoc,← hh,mul_assoc,hv,mul_one]⟩
  obtain ⟨r,hr⟩ := h1.trans (pow_dvd_pow _ hl)
  rw [hr,mul_assoc d,mul_assoc d] at he
  have h2 := mul_left_cancel₀ hd he
  exact hz (by rw [← h2,map_mul,map_mul,ha,mul_zero,zero_mul])

variable [CharP (ResidueField V) 13]

lemma chart7 (hd : d≠0) (ha : π a=0) (hz : π z≠0)
    (hf : F7 a b=d*l) (hx : Z7 a b=d*z) : a^2∣b := by
  by_contra hn
  obtain ⟨r,hr,hr0⟩ := reverse hn
  have hy : π (1716*r^4-3696*r^3+2520*r^2-560*r+20)≠0 := by
    simp only [map_add,map_sub,map_mul,map_pow,map_ofNat,hr0,zero_pow (by decide : 4≠0),
      zero_pow (by decide : 3≠0),zero_pow (by decide : 2≠0),mul_zero,sub_zero,zero_add]
    exact_mod_cast (show ((20:ℕ):ResidueField V)≠0 from fun h =>
      (by decide : ¬13∣20) ((CharP.cast_eq_zero_iff _ 13 _).mp h))
  apply reverse_false (b:=b) (n:=4) (l:=l)
    (y:= -44352*r^6+158592*r^5-219840*r^4+147712*r^3-48832*r^2+7040*r-320)
    hd ha hz hy _ _ (by decide)
  · rw [← hf,F7]
    rw [show a^8=(a^2)^4 by ring,show a^6=(a^2)^3 by ring,
      show a^4=(a^2)^2 by ring,hr]
    ring
  rw [← hx,Z7]
  rw [show a^13=a*(a^2)^6 by ring,show a^11=a*(a^2)^5 by ring,
    show a^9=a*(a^2)^4 by ring,show a^7=a*(a^2)^3 by ring,
    show a^5=a*(a^2)^2 by ring,show a^3=a*a^2 by ring,hr]
  ring


lemma chart8 (hd : d≠0) (ha : π a=0) (hz : π z≠0)
    (hf : G8 a b=d*l) (hx : Z8 a b=d*z) : a^2∣b := by
  by_contra hn
  obtain ⟨r,hr,hr0⟩ := reverse hn
  have hy : π (8008*r^5-24024*r^4+25872*r^3-11760*r^2+1960*r-56)≠0 := by
    simp only [map_add,map_sub,map_mul,map_pow,map_ofNat,hr0,zero_pow (by decide : 5≠0),
      zero_pow (by decide : 4≠0),zero_pow (by decide : 3≠0),zero_pow (by decide : 2≠0),
      mul_zero,sub_zero,zero_add,zero_sub,neg_ne_zero]
    exact_mod_cast (show ((56:ℕ):ResidueField V)≠0 from fun h =>
      (by decide : ¬13∣56) ((CharP.cast_eq_zero_iff _ 13 _).mp h))
  apply reverse_false (b:=b) (n:=5) (l:=l)
    (y:= -92400*r^6+330720*r^5-458832*r^4+308544*r^3-102032*r^2+14560*r-560)
    hd ha hz hy _ _ (by decide)
  · rw [← hf,G8]
    rw [show a^10=(a^2)^5 by ring,show a^8=(a^2)^4 by ring,show a^6=(a^2)^3 by ring,
      show a^4=(a^2)^2 by ring,hr]
    ring
  rw [← hx,Z8]
  rw [show a^13=a*(a^2)^6 by ring,show a^11=a*(a^2)^5 by ring,
    show a^9=a*(a^2)^4 by ring,show a^7=a*(a^2)^3 by ring,
    show a^5=a*(a^2)^2 by ring,show a^3=a*a^2 by ring,hr]
  ring

end MF01.LastGate.ContactLift.Local
