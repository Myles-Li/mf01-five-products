import NLA.MF01.ContactCharts

/-! A common residue scale bounds a power of 13 on either side.
All divisions take place in the valuation ring, by proved units. -/
open IsLocalRing
namespace MF01.LastGate.ContactLift.Local
variable {K : Type*} [Field K] {V : ValuationSubring K}
local notation "π" => residue V
variable {a d l m z w f g h p q k : V} {j e : ℕ}

lemma compare_aux (hd : d≠0) (hz : π z≠0) (hj : j+1+e=13)
    (hf : a^j*(w-1)*f=d*l) (hg : a^(j+1)*(w-1)*g=d*m)
    (hh : a^13*(w-1)*h=d*z) :
    a≠0 ∧ w-1≠0 ∧ f*z=a^e*h*(a*l) ∧ g*z=a^e*h*m := by
  have hn : a^13*(w-1)*h≠0 := by
    rw [hh]
    exact mul_ne_zero hd (fun h => hz (h ▸ map_zero _))
  have ha : a≠0 := fun he => hn (by simp [he])
  have hw : w-1≠0 := fun he => hn (by simp [he])
  have hh' : a^(j+1)*a^e*(w-1)*h=d*z := by rw [← pow_add,hj,hh]
  refine ⟨ha,hw,?_,?_⟩
  · apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero j ha) hw)
    rw [pow_succ] at hh'
    linear_combination z*hf-l*hh'
  apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero (j+1) ha) hw)
  linear_combination z*hg-m*hh'

variable [CharP (ResidueField V) 13]

lemma scale_factor {U W B : V} {i : ℕ}
    (hd : d≠0) (ha : π a=0) (hz : π z≠0) (hj : j+1+e=13) (he : e≠0)
    (hf : a^j*(w-1)*f=d*l) (hg : a^(j+1)*(w-1)*g=d*m)
    (hh : a^13*(w-1)*h=d*z)
    (hc : w^i=U*f+W*g+13*B) (hp : p*f-q*g=13*k)
    (hu : π w=0 → π h≠0 ∧ π q≠0 ∧ π k≠0) :
    π w=0 ∧ (∃ Z, a^13=d*Z ∧ π Z≠0) ∧
      ∃ R, (13:V)=a^e*R ∧ (π m≠0 → π R≠0) := by
  obtain ⟨-,-,hf',hg'⟩ := compare_aux hd hz hj hf hg hh
  have h13 : (13:ResidueField V)=0 := by
    exact_mod_cast (CharP.cast_eq_zero_iff (ResidueField V) 13 13).mpr dvd_rfl
  have hw : π w=0 := by
    have hx : π w^i * π z=0 := by
      rw [← map_pow,← map_mul,hc,add_mul,add_mul,mul_assoc U,mul_assoc W,hf',hg']
      simp only [map_add,map_mul,map_pow,map_ofNat,ha,zero_pow he,h13,mul_zero,zero_mul,zero_add]
    exact eq_zero_of_pow_eq_zero ((mul_eq_zero.mp hx).resolve_right hz)
  obtain ⟨hh0,hq,hk⟩ := hu hw
  have hv : π ((w-1)*h)≠0 := by simp [hw,hh0]
  obtain ⟨v,hv'⟩ := ((residue_ne_zero_iff_isUnit _).mp hv).exists_right_inv
  have hv0 : π v≠0 := fun hx => one_ne_zero (by
    rw [← map_one (π),← hv',map_mul,hx,mul_zero])
  have hx := mul_ne_zero hk hz
  rw [← map_mul] at hx
  obtain ⟨x,hx'⟩ := ((residue_ne_zero_iff_isUnit _).mp hx).exists_right_inv
  have hx0 : π x≠0 := fun ht => one_ne_zero (by
    rw [← map_one (π),← hx',map_mul,ht,mul_zero])
  refine ⟨hw,⟨z*v,?_,by rw [map_mul]; exact mul_ne_zero hz hv0⟩,
    h*(p*(a*l)-q*m)*x,?_,?_⟩
  · rw [← mul_assoc,← hh,mul_assoc (a^13),mul_assoc (a^13),hv',mul_one]
  · calc
      (13:V) = 13*(k*z*x) := by rw [hx',mul_one]
      _ = (p*(f*z)-q*(g*z))*x := by rw [← mul_assoc p,← mul_assoc q,← sub_mul,hp];ring
      _ = _ := by rw [hf',hg'];ring
  intro hm
  simp [ha,hq,hm,hx0,hh0]

omit [CharP (ResidueField V) 13] in
lemma raise_scale (h1 : ∃ Z, a^13=d*Z ∧ π Z≠0)
    (h2 : ∃ R, (13:V)=a^e*R ∧ (π m≠0 → π R≠0)) :
    ∃ c, (13:V)^13=d^e*c ∧ (π m≠0 → π c≠0) := by
  obtain ⟨Z,hZ,hz⟩ := h1
  obtain ⟨R,hR,hr⟩ := h2
  refine ⟨Z^e*R^13,?_,fun hm => ?_⟩
  · rw [hR,mul_pow,← pow_mul,mul_comm e 13,pow_mul,hZ,mul_pow,mul_assoc]
  rw [map_mul,map_pow,map_pow]
  exact mul_ne_zero (pow_ne_zero _ hz) (pow_ne_zero _ (hr hm))

end MF01.LastGate.ContactLift.Local
