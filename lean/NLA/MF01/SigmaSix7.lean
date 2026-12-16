import NLA.MF01.SigmaThree7

open IsLocalRing
namespace MF01.Whole7.SigmaJet

variable {R : Type*} [CommRing R] [IsDomain R] [PreValuationRing R]
  [CharP (ResidueField R) 7]
local notation "π" => residue R
variable {s w y : R}

lemma reversed_bezout {F : Type*} [Field F] [CharP F 7] (x : F)
    (f : 2*x^4+3*x^3+5*x^2+2=0)
    (g : 4*x^3+6*x^2+3*x+2=0) : False := by
  have h7 : (7:F)=0 := by exact_mod_cast CharP.cast_eq_zero _ 7
  apply one_ne_zero (α:=F)
  linear_combination (4*x^2+3)*f+(5*x^3+2*x+1)*g-
    (4*x^6+6*x^5+7*x^4+5*x^3+5*x^2+x+1)*h7

lemma no_last (hn : s≠0) (hs : π s=0) (hw : π w=0)
    (h : Forces false s w y) (hd : s∣w^2) : False := by
  obtain ⟨f,g,_⟩ := h _ (adequate_last hs hw hd)
  obtain ⟨v,hv⟩ := hd
  simp only [result17,result21,total,atomVal,pow_zero,mul_one,one_mul,Int.cast_ofNat,add_zero] at f g
  have ww (i : ℕ) : w^(2*i)=(s*v)^i := by rw [pow_mul,hv]
  rw [show w^16=(s*v)^8 from ww 8,show w^12=(s*v)^6 from ww 6,
    show w^8=(s*v)^4 from ww 4] at f
  rw [show w^44=(s*v)^10*w^24 by rw [← ww 10,← pow_add],
    show w^12=(s*v)^6 from ww 6,show w^8=(s*v)^4 from ww 4,
    show w^4=(s*v)^2 from ww 2] at g
  have ff : π (2*v^8+3*v^6+5*v^4+2)=0 :=
    visible (pow_ne_zero 10 hn) (by convert f using 1;ring)
  have gg : π (5*v^10*w^24+4*v^6+6*v^4+3*v^2+2)=0 :=
    visible (pow_ne_zero 10 hn) (by convert g using 1;ring)
  simp only [map_add,map_mul,map_pow,map_ofNat,hw,zero_pow (by decide : 24≠0)] at ff gg
  exact reversed_bezout ((π v)^2) (by linear_combination ff) (by linear_combination gg)

lemma no_first (hn : w≠0) (hw : π w=0) (h : Forces false s w y)
    (hd : w^14∣s) : False := by
  obtain ⟨_,g,_⟩ := h _ (adequate_first hw hd)
  obtain ⟨v,hv⟩ := hd
  simp only [result21,total,atomVal,pow_zero,mul_one,one_mul,Int.cast_ofNat,add_zero,hv] at g
  have gg : π (5+4*v^4*w^24+6*v^6*w^48+3*v^8*w^72+2*v^10*w^96)=0 :=
    visible (pow_ne_zero 44 hn) (by convert g using 1;ring)
  have h5 : (5:ResidueField R)≠0 := by exact_mod_cast Square7.nz (R:=R) 5 (by decide)
  apply h5
  simpa [hw,map_ofNat] using gg

lemma no_between (hn : s≠0) (hnw : w≠0) (hw : π w=0) (h : Forces false s w y)
    (ht : ¬s∣w^2) {t : R} (he : s=w^2*t) (hd : t∣w^12) : False := by
  have ht0 : π t=0 := by
    by_contra hh
    obtain ⟨v,hv⟩ := ((residue_ne_zero_iff_isUnit t).mp hh).exists_right_inv
    exact ht ⟨v,by rw [he,mul_assoc,hv,mul_one]⟩
  have hnt : t≠0 := by intro e;rw [e,mul_zero] at he;exact hn he
  have f := (h _ (adequate_between hw he hd)).1
  simp only [result17,total,atomVal,pow_zero,mul_one,Int.cast_ofNat,add_zero,he] at f
  have ff : π (2+3*t^2+5*t^4+2*t^8)=0 :=
    visible (mul_ne_zero (pow_ne_zero 20 hnw) (pow_ne_zero 2 hnt))
      (by convert f using 1;ring)
  have h2 : (2:ResidueField R)≠0 := by exact_mod_cast Square7.nz (R:=R) 2 (by decide)
  apply h2
  simpa [ht0,map_ofNat] using ff

lemma no_six (hs : s≠0) (hw : w≠0) (hs0 : π s=0) (hw0 : π w=0)
    (h : Forces false s w y) : False := by
  have ht := (PreValuationRing.iff_dvd_total.mp (inferInstance : PreValuationRing R)).total
  by_cases hd : s∣w^2
  · exact no_last hs hs0 hw0 h hd
  obtain ⟨t,he⟩ := (ht s (w^2)).resolve_left hd
  rcases ht t (w^12) with h1|⟨v,hv⟩
  · exact no_between hs hw hw0 h hd he h1
  · exact no_first hw hw0 h ⟨v,by rw [he,hv,← mul_assoc,← pow_add]⟩

end MF01.Whole7.SigmaJet
