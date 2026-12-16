import NLA.MF01.JetB19

/-! Discharge all valuation scales and remove k=6x² from the collision
    classification. The conclusion starts from a genuine candidate. -/
open Polynomial IsLocalRing
namespace MF01.Hermite19.Jets
open Terms19.ColPack.AtZero

variable {V : ValuationSubring K}

lemma reverse_divisor {x y : V} (h : ¬x ∣ y) :
    ∃ l, x=y*l ∧ residue V l=0 := by
  obtain ⟨l,hl⟩ := ((PreValuationRing.iff_dvd_total.mp
    (inferInstance : PreValuationRing V)).total x y).resolve_left h
  refine ⟨l,hl,?_⟩
  by_contra hn
  obtain ⟨v,hv⟩ := (Cubic19.unit_of_residue hn).exists_right_inv
  exact h ⟨v,by rw [hl,mul_assoc,hv,mul_one]⟩

variable [CharP (ResidueField V) 19]

theorem ResidualChart.exclude (g : ResidualChart V) : False := by
  rcases (PreValuationRing.iff_dvd_total.mp
      (inferInstance : PreValuationRing V)).total g.a g.z with ha|hz
  · by_cases hb : g.a^9 ∣ g.b
    · exact g.caseA ha hb
    obtain ⟨l,hl,rl⟩ := reverse_divisor hb
    obtain ⟨y,hy⟩ := ha
    exact g.caseB g.ra rl hy (mul_one g.a).symm hl (.inl (by simp))
  by_cases hb : g.z^9 ∣ g.b
  · exact g.caseZ hb
  obtain ⟨l,hl,rl⟩ := reverse_divisor hb
  obtain ⟨x,hx⟩ := hz
  exact g.caseB g.rz rl (mul_one g.z).symm hx hl (.inr (by simp))

theorem no_repeated (c : CollisionInput V) (r : ResidueField V) :
    c.m.map (residue V)≠(X+C r)^4 := by
  intro he
  by_cases hr : r=0
  · exact c.not_pure (by simpa only [hr,map_zero,add_zero] using he)
  obtain ⟨g⟩ := repeated_chart c he hr
  exact g.exclude

def rest {F : Type*} [Field F] (m : F[X]) : Prop :=
  (m.coeff 3=0 ∧ m.coeff 1=0 ∧ Terms19.evenFactor (m.coeff 2) (m.coeff 0)=0) ∨
  (m.coeff 3≠0 ∧ ∃ k, (k-3*(m.coeff 3)^2)*
      (k^2+13*(m.coeff 3)^2*k+16*(m.coeff 3)^4)=0 ∧
    m=(X^2+C (10*m.coeff 3)*X+C k)^2)

theorem residual_cases (c : CollisionInput V) : rest (c.m.map (residue V)) := by
  rcases c.two_cases.2.2.2 with he|⟨hx,k,hk,hq⟩
  · exact .inl he
  let x := (c.m.map (residue V)).coeff 3
  have h6 : k-6*x^2≠0 := by
    intro h
    have hp : (19:ResidueField V)=0 := by exact_mod_cast CharP.cast_eq_zero _ 19
    apply no_repeated c (5*x)
    rw [hq,sub_eq_zero.mp h,show 6*x^2=(5*x)^2 by linear_combination -x^2*hp]
    change (X^2+C (10*x)*X+C ((5*x)^2))^2=_
    simp only [map_mul,map_ofNat,map_pow]
    ring
  refine .inr ⟨hx,k,?_,hq⟩
  unfold shapes at hk
  rw [mul_right_comm] at hk
  exact (mul_eq_zero.mp hk).resolve_right h6

theorem residual_collision (hc : Candidate 9 19) :
    ∃ V : ValuationSubring K, CharP (ResidueField V) 19 ∧
      ∃ c : CollisionInput V, residue V c.a=0 ∧ residue V c.b=0 ∧
        (∀ r : ResidueField V, c.m.map (residue V) ≠ (X+C r)^4) ∧ rest (c.m.map (residue V)) := by
  obtain ⟨V,hp,c,ha,hb,_⟩ := nonpure_collision hc
  let _ : CharP (ResidueField V) 19 := hp
  exact ⟨V,hp,c,ha,hb,no_repeated c,residual_cases c⟩

end MF01.Hermite19.Jets
