import NLA.MF01.ContactScale

/-! Two small integral Bézout identities on each chart determine
the relative divisibilities at the two endpoints. -/
open IsLocalRing
namespace MF01.LastGate.ContactLift.Local
variable {K : Type*} [Field K] {V : ValuationSubring K} [CharP (ResidueField V) 13]
local notation "π" => residue V
variable {a b d l m z : V}

lemma bound7 (hd : d≠0) (ha : π a=0) (hz : π z≠0)
    (hf : F7 a b=d*l) (hg : G7 a b=d*m) (hh : Z7 a b=d*z) :
    ∃ w, b=a^2*w ∧ π w=0 ∧ (∃ Z, a^13=d*Z ∧ π Z≠0) ∧
      ∃ R, (13:V)=a^4*R ∧ (π m≠0 → π R≠0) := by
  obtain ⟨w,hw⟩ := chart7 hd ha hz hf hh
  refine ⟨w,hw,?_⟩
  subst b
  refine scale_factor (f:=20*w^3-540*w^2+1980*w-1716) (g:=-240*w^3+2000*w^2-4048*w+2288)
    (h:=-320*w^5+6720*w^4-42112*w^3+105600*w^2-114240*w+44352)
    (U:=-4*w+1) (W:=4*w-2) (B:=80*w^4-820*w^3+2204*w^2-2007*w+484)
    (p:=-6*w^2-2*w-5) (q:=-6*w^2+6*w+4)
    (k:=-120*w^5+1280*w^4-3556*w^3+3004*w^2-308*w-44)
    (j:=8) (i:=1) (l:=l) hd ha hz (by decide) (by decide) ?_ ?_ ?_ ?_ ?_ ?_
  · rw [← hf,F7];ring
  · rw [← hg,G7];ring
  · rw [← hh,Z7];ring
  · ring
  · ring
  intro hw
  simp only [map_add,map_sub,map_mul,map_neg,map_pow,map_ofNat,hw]
  norm_num
  have h44352 : (44352:ResidueField V)≠0 := by
    exact_mod_cast (show ((44352:ℕ):ResidueField V)≠0 from fun h =>
      (by decide : ¬13∣44352) ((CharP.cast_eq_zero_iff _ 13 _).mp h))
  have h4 : (4:ResidueField V)≠0 := by
    exact_mod_cast (show ((4:ℕ):ResidueField V)≠0 from fun h =>
      (by decide : ¬13∣4) ((CharP.cast_eq_zero_iff _ 13 _).mp h))
  have h44 : (44:ResidueField V)≠0 := by
    exact_mod_cast (show ((44:ℕ):ResidueField V)≠0 from fun h =>
      (by decide : ¬13∣44) ((CharP.cast_eq_zero_iff _ 13 _).mp h))
  exact ⟨h44352,h4,h44⟩

lemma bound8 (hd : d≠0) (ha : π a=0) (hz : π z≠0)
    (hf : F8 a b=d*l) (hg : G8 a b=d*m) (hh : Z8 a b=d*z) :
    ∃ w, b=a^2*w ∧ π w=0 ∧ (∃ Z, a^13=d*Z ∧ π Z≠0) ∧
      ∃ R, (13:V)=a^3*R ∧ (π m≠0 → π R≠0) := by
  obtain ⟨w,hw⟩ := chart8 hd ha hz hg hh
  refine ⟨w,hw,?_⟩
  subst b
  refine scale_factor (f:=-280*w^3+3080*w^2-8008*w+5720) (g:=-56*w^4+1904*w^3-9856*w^2+16016*w-8008)
    (h:=-560*w^5+14000*w^4-88032*w^3+220512*w^2-238320*w+92400)
    (U:=2*w+6) (W:=3) (B:=56*w^4-784*w^3+2085*w^2-880*w-792)
    (p:=-4*w^2+6*w-2) (q:=6*w-1)
    (k:=112*w^5-1960*w^4+8624*w^3-14080*w^2+8800*w-1496)
    (j:=9) (i:=2) (l:=l) hd ha hz (by decide) (by decide) ?_ ?_ ?_ ?_ ?_ ?_
  · rw [← hf,F8];ring
  · rw [← hg,G8];ring
  · rw [← hh,Z8];ring
  · ring
  · ring
  intro hw
  simp only [map_add,map_sub,map_mul,map_neg,map_pow,map_ofNat,map_one,hw]
  norm_num
  have h92400 : (92400:ResidueField V)≠0 := by
    exact_mod_cast (show ((92400:ℕ):ResidueField V)≠0 from fun h =>
      (by decide : ¬13∣92400) ((CharP.cast_eq_zero_iff _ 13 _).mp h))
  have h1496 : (1496:ResidueField V)≠0 := by
    exact_mod_cast (show ((1496:ℕ):ResidueField V)≠0 from fun h =>
      (by decide : ¬13∣1496) ((CharP.cast_eq_zero_iff _ 13 _).mp h))
  exact ⟨h92400,h1496⟩

theorem compare_powers {a' b' l' m' z' : V}
    (hd : d≠0) (hd0 : π d=0) (ha : π a=0) (ha' : π a'=0)
    (hf : F7 a b=d*l) (hg : G7 a b=d*m) (hh : Z7 a b=d*z)
    (hf' : F8 a' b'=d*l') (hg' : G8 a' b'=d*m') (hh' : Z8 a' b'=d*z')
    (hz : π z≠0) (hz' : π z'≠0) : π m'=0 := by
  obtain ⟨_,_,_,hs,hr⟩ := bound7 hd ha hz hf hg hh
  obtain ⟨_,_,_,hs',hr'⟩ := bound8 hd ha' hz' hf' hg' hh'
  obtain ⟨c,hc,-⟩ := raise_scale hs hr
  obtain ⟨c',hc',hu⟩ := raise_scale hs' hr'
  have he : d*c=c' := by
    apply mul_left_cancel₀ (pow_ne_zero 3 hd)
    rw [← mul_assoc,← pow_succ,← hc,hc']
  by_contra hn
  exact hu hn (by rw [← he,map_mul,hd0,zero_mul])

end MF01.LastGate.ContactLift.Local
