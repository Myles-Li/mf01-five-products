import NLA.MF01.JetEvenB19

/-! Exclude every square with zero cubic coefficient over the
    residue field. Return the reduced alternatives for the candidate. -/
open Polynomial IsLocalRing
namespace MF01.Hermite19.Jets

variable {V : ValuationSubring K} [CharP (ResidueField V) 19]
local notation "π" => residue V

theorem Even.Case.exclude (g : Even.Case V) : False := by
  rcases (PreValuationRing.iff_dvd_total.mp
      (inferInstance : PreValuationRing V)).total g.a g.z with ha|hz
  · by_cases hb : g.a^9 ∣ g.b
    · exact g.caseA ha hb
    obtain ⟨y,hy⟩ := ha
    have s : Even.Scale g g.a 1 y :=
      ⟨g.ra,hy,(mul_one g.a).symm,reverse_divisor hb⟩
    exact s.impossible (.inl (by simp))
  by_cases hb : g.z^9 ∣ g.b
  · exact g.caseZ hb
  obtain ⟨x,hx⟩ := hz
  have s : Even.Scale g g.z x 1 :=
    ⟨g.rz,(mul_one g.z).symm,hx,reverse_divisor hb⟩
  exact s.impossible (.inr (by simp))

theorem no_even_square (c : CollisionInput V) (r : ResidueField V) :
    c.m.map π≠(X^2+C r)^2 := by
  intro he
  by_cases hr : r=0
  · exact c.not_pure (by simpa only [hr,map_zero,add_zero,← pow_mul] using he)
  obtain ⟨g⟩ := Even.square_chart c he hr
  exact g.exclude

def remaining {F : Type*} [Field F] (m : F[X]) : Prop :=
  (∃ y s, m=X^4+C y*X^2+C s ∧ y^2≠4*s ∧
    y*(y^2+11*s)*(y^4+10*y^2*s+17*s^2)=0) ∨
  (m.coeff 3≠0 ∧ ∃ k, (k-3*(m.coeff 3)^2)*
      (k^2+13*(m.coeff 3)^2*k+16*(m.coeff 3)^4)=0 ∧
    m=(X^2+C (10*m.coeff 3)*X+C k)^2)

theorem remaining_cases (c : CollisionInput V) : remaining (c.m.map π) := by
  rcases residual_cases c with ⟨h3,h1,ht⟩|h
  · let m := c.m.map π
    let y := m.coeff 2
    let s := m.coeff 0
    have hd : m.natDegree=4 := (c.monic.natDegree_map π).trans c.degree
    have h4 : m.coeff 4=1 := by rw [← hd,coeff_natDegree,(c.monic.map π).leadingCoeff]
    have he : m=X^4+C y*X^2+C s := by
      ext i
      rw [coeff_add,coeff_add,coeff_X_pow,coeff_C_mul_X_pow,coeff_C]
      change m.coeff 3=0 at h3
      change m.coeff 1=0 at h1
      by_cases hi : i≤4
      · have : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 := by omega
        rcases this with rfl|rfl|rfl|rfl|rfl <;> norm_num [h3,h1,h4,y,s]
      rw [coeff_eq_zero_of_natDegree_lt (by omega),if_neg (by omega),if_neg (by omega),
        if_neg (by omega),add_zero,add_zero]
    have hn : y^2≠4*s := by
      intro hy
      have hp : (19:ResidueField V)=0 := by exact_mod_cast CharP.cast_eq_zero _ 19
      apply no_even_square c (10*y)
      change m=_
      have h2 : y=2*(10*y) := by linear_combination -y*hp
      have hs : s=(10*y)^2 := by
        apply mul_left_cancel₀ (show (4:ResidueField V)≠0 by
          exact_mod_cast nonzero (F:=ResidueField V) (n:=4) (by decide))
        linear_combination -hy-21*y^2*hp
      rw [he,hs,show C y=C (2*(10*y)) from congrArg C h2]
      simp only [map_mul,map_ofNat,map_pow]
      ring
    refine .inl ⟨y,s,he,hn,?_⟩
    have hn' : y^2+15*s≠0 := by
      intro h
      have hp : (19:ResidueField V)=0 := by exact_mod_cast CharP.cast_eq_zero _ 19
      apply hn
      linear_combination h-s*hp
    change y*(y^2+15*s)*(y^2+11*s)*(y^4+10*y^2*s+17*s^2)=0 at ht
    rw [mul_right_comm y,mul_right_comm _ (y^2+15*s)] at ht
    exact (mul_eq_zero.mp ht).resolve_right hn'
  exact .inr h

theorem remaining_collision (hc : Candidate 9 19) :
    ∃ V : ValuationSubring K, CharP (ResidueField V) 19 ∧
      ∃ c : CollisionInput V, residue V c.a=0 ∧ residue V c.b=0 ∧
        (∀ r : ResidueField V, c.m.map (residue V) ≠ (X+C r)^4) ∧
        (∀ r : ResidueField V, c.m.map (residue V) ≠ (X^2+C r)^2) ∧
        remaining (c.m.map (residue V)) := by
  obtain ⟨V,hp,c,ha,hb,h,_⟩ := residual_collision hc
  let _ : CharP (ResidueField V) 19 := hp
  exact ⟨V,hp,c,ha,hb,h,no_even_square c,remaining_cases c⟩

end MF01.Hermite19.Jets
