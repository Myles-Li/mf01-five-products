import NLA.MF01.JetTriLeading19

/-! Discharging the ordinary even direction leaves precisely the
    non-even square chart, with normalized linear coefficient 2. -/
open IsLocalRing Polynomial
namespace MF01.Hermite19.Jets.Cubic
open JetRadix.Tri.Even Co

namespace Ordinary
variable {F : Type*} [Field F] [CharP F 19] {v x y X Y : F}

lemma incompatible (hv : relation v) (hy : y≠0) (hX : X≠0) (hxy : x*Y=0)
    (he : short v x y X Y=0) (hf : high v x y X Y tau=0) : False := by
  unfold short at he
  unfold high at hf
  by_cases hY : Y=0
  · rw [hY,mul_zero,zero_mul,zero_add] at he hf
    exact high_kernel hv hy ((mul_eq_zero.mp he).resolve_left hX)
      ((mul_eq_zero.mp hf).resolve_left hX)
  have hx := (mul_eq_zero.mp hxy).resolve_right hY
  subst x
  apply low_kernel (X:=X) hv hY
  · apply mul_right_cancel₀ (pow_ne_zero 2 hy)
    linear_combination he
  apply mul_right_cancel₀ (pow_ne_zero 4 hy)
  unfold B0 B1
  linear_combination hf

variable {V : ValuationSubring K} [CharP (ResidueField V) 19]

theorem exclude (g : Case V) : ¬ Branch g := by
  intro hg
  obtain ⟨s⟩ := exists_scales g
  obtain ⟨hb,hz,hc⟩ := s.force hg
  have he := s.first hc
  have hr := JetRadix.Tri.relation_map _ (residue V) g.root
  obtain ⟨hy,hX⟩ := ends hr s.hw s.ht s.xy he
  exact incompatible hr hy hX s.xy he (s.second hg hb hz (s.late hb hy hX))

end Ordinary

theorem Case.only_square {V : ValuationSubring K} [CharP (ResidueField V) 19] (g : Case V) :
    g.m.coeff 1=2 ∧ g.m.map (residue V)=(1+X+C g.r*X^2)^2 :=
  g.branches.resolve_left (Ordinary.exclude g)

theorem square_only (hc : Candidate 9 19) :
    ∃ V : ValuationSubring K, CharP (ResidueField V) 19 ∧
      ∃ g : Case V, g.m.coeff 1=2 ∧ g.m.map (residue V)=(1+X+C g.r*X^2)^2 := by
  obtain ⟨V,hp,⟨g⟩⟩ := both_cubic hc
  let _ : CharP (ResidueField V) 19 := hp
  exact ⟨V,hp,g,g.only_square⟩

end MF01.Hermite19.Jets.Cubic
