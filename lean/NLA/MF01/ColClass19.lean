import NLA.MF01.ColSquare
import NLA.MF01.CollisionOnly19

/-! Complete residue-field classification of a surviving collision.
All conclusions apply over arbitrary extensions of the field of 19 elements. -/

open Polynomial IsLocalRing
namespace MF01.Hermite19
open Terms19.ColPack.AtZero

variable {F : Type*} [Field F] [CharP F 19] {m S B L E : F[X]}

theorem nonzero_cubic_collision (hm : m.Monic) (hd : m.natDegree = 4)
    (a b : F) (hx : m.coeff 3 ≠ 0)
    (h : Six (X^28*m+(C (b*9)*X^19+C (a*12)*X^27)) S B L E) :
    a=0 ∧ b=0 ∧ ∃ k, shapes (m.coeff 3) k=0 ∧
      m = (X^2+C (10*m.coeff 3)*X+C k)^2 := by
  let x : Terms19.Point F := ⟨m.coeff 3,m.coeff 2,m.coeff 1,m.coeff 0,a*12⟩
  have he : m=X^4+C x.y*X^3+C x.z*X^2+C x.w*X+C x.a := by
    have h4 : m.coeff 4 = 1 := by rw [← hd,coeff_natDegree,hm.leadingCoeff]
    ext i
    dsimp only [x]
    rw [coeff_add,coeff_add,coeff_add,coeff_add,coeff_X_pow,coeff_C_mul_X_pow,
      coeff_C_mul_X_pow,coeff_C_mul_X,coeff_C]
    by_cases hi : i ≤ 4
    · have : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 := by omega
      rcases this with rfl|rfl|rfl|rfl|rfl <;> norm_num [h4]
    · rw [coeff_eq_zero_of_natDegree_lt (by omega),if_neg (by omega),if_neg (by omega),
        if_neg (by omega),if_neg (by omega),if_neg (by omega)]
      simp only [add_zero]
  have hP : X^28*m+(C (b*9)*X^19+C (a*12)*X^27) = poly x (b*9) := by
    rw [he,poly]
    change X^28*_+(C (b*9)*X^19+C x.b*X^27) = _
    ring
  rw [hP] at h
  obtain ⟨ha,hb,k,hk,hq⟩ := square_cases x (b*9) h hx
  have h9 : (9:F) ≠ 0 := by exact_mod_cast cast19_ne (F:=F) 9 (by decide)
  have h12 : (12:F) ≠ 0 := by exact_mod_cast cast19_ne (F:=F) 12 (by decide)
  exact ⟨(mul_eq_zero.mp ha).resolve_right h12,(mul_eq_zero.mp hb).resolve_right h9,
    k,hk,he.trans hq⟩

namespace CollisionInput
variable {V : ValuationSubring K} [CharP (ResidueField V) 19] (d : CollisionInput V)
local notation "π" => residue V

theorem nonzero (hx : (d.m.map π).coeff 3 ≠ 0) :
    π d.a=0 ∧ π d.b=0 ∧ ∃ k, shapes ((d.m.map π).coeff 3) k=0 ∧
      d.m.map π=(X^2+C (10*(d.m.map π).coeff 3)*X+C k)^2 :=
  nonzero_cubic_collision (d.monic.map π) ((d.monic.natDegree_map π).trans d.degree)
    _ _ hx d.rows_mod

theorem first_vanishes : π d.a=0 := by
  by_cases hx : (d.m.map π).coeff 3 = 0
  · exact (d.even hx).1
  exact (d.nonzero hx).1

theorem pure_iff : d.m.map π=X^4 ↔ π d.b≠0 := by
  refine ⟨fun h => (d.pure h).2,fun hb => ?_⟩
  by_cases hx : (d.m.map π).coeff 3 = 0
  · exact (d.even hx).2.2.1.resolve_left hb
  exact (hb (d.nonzero hx).2.1).elim

theorem classified :
    π d.a=0 ∧
    ((π d.b≠0 ∧ d.m.map π=X^4) ∨
     (π d.b=0 ∧ (d.m.map π).coeff 3=0 ∧ (d.m.map π).coeff 1=0 ∧
       Terms19.evenFactor ((d.m.map π).coeff 2) ((d.m.map π).coeff 0)=0) ∨
     (π d.b=0 ∧ (d.m.map π).coeff 3≠0 ∧
       ∃ k, shapes ((d.m.map π).coeff 3) k=0 ∧
         d.m.map π=(X^2+C (10*(d.m.map π).coeff 3)*X+C k)^2)) := by
  refine ⟨d.first_vanishes,?_⟩
  by_cases hb : π d.b=0
  · right
    by_cases hx : (d.m.map π).coeff 3=0
    · exact .inl ⟨hb,hx,(d.even hx).2.1,(d.even hx).2.2.2⟩
    exact .inr ⟨hb,hx,(d.nonzero hx).2.2⟩
  exact .inl ⟨hb,d.pure_iff.mpr hb⟩

end CollisionInput

theorem classified_collision (hc : Candidate 9 19) :
    ∃ V : ValuationSubring K, CharP (ResidueField V) 19 ∧
      ∃ d : CollisionInput V, residue V d.a=0 ∧
        (d.m.map (residue V)=X^4 ↔ residue V d.b ≠ 0) := by
  obtain ⟨V,hp,⟨d⟩⟩ := surviving_collision hc
  let _ : CharP (ResidueField V) 19 := hp
  exact ⟨V,hp,d,d.first_vanishes,d.pure_iff⟩

end MF01.Hermite19
