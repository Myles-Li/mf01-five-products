import NLA.MF01.TwinsWindow

/-! The 4,5 submatrix has determinant congruent to one. Its inverse
exists in the original ring, even at a ramified place. -/
open Polynomial IsLocalRing
namespace MF01.LastGate.ContactLift.Ends.Twins
open Zoom
variable {V : ValuationSubring AlgClosureReal}
local notation "π" => residue V


variable {S B I Z A D : V[X]} {k : ℕ} {t : V}

lemma solve_two {a b c x y u v : V} (ha : π a=1) (hc : π c=0)
    (he : a*x+b*(t*y)=t^2*u) (hf : c*x+a*(t*y)=t^2*v) (ht : t≠0) :
    ∃ r s : V, x=t^2*r ∧ y=t*s := by
  have hn : π (a^2-b*c)≠0 := by rw [map_sub,map_pow,map_mul,ha,hc];simp
  obtain ⟨d,hd⟩ := ((residue_ne_zero_iff_isUnit _).mp hn).exists_right_inv
  refine ⟨(a*u-b*v)*d,(a*v-c*u)*d,?_,?_⟩
  · linear_combination a*d*he-b*d*hf-x*hd
  apply mul_left_cancel₀ ht
  linear_combination a*d*hf-c*d*he-t*y*hd

lemma Window.first_two (h : Window k t S B I Z A D) (hk : 5<k)
    (h4 : π (D.coeff 4)=1) (h5 : π (D.coeff 5)=0) :
    ∃ r s : V, I.coeff 0=t^2*r ∧ I.coeff 1=t*s := by
  obtain ⟨F,hF,_⟩ := Window.tail t I
  let Y := D*(X^2*F.comp (C t*X))
  have he (i : ℕ) (hl : 3 ≤ i) (hu : i<k) :
      D.coeff i*I.coeff 0+D.coeff (i-1)*(t*I.coeff 1)=
        t^2*((A^2).coeff i-Y.coeff i-t^(i-3)*Z.coeff i) := by
    have hh := h.row i (by omega) hu
    rw [hF,mul_add,mul_add,← mul_assoc D (C (t*I.coeff 1)),
      mul_left_comm D (C (t^2)),coeff_add,coeff_add,coeff_mul_C,coeff_C_mul,
      show i-1=2+(i-3) by omega,pow_add] at hh
    have hp : (D*C (t*I.coeff 1)*X).coeff i=D.coeff (i-1)*(t*I.coeff 1) := by
      conv_lhs => arg 2;rw [show i=i-1+1 by omega]
      rw [coeff_mul_X,coeff_mul_C]
    rw [hp] at hh
    unfold Y;linear_combination hh
  exact solve_two h4 h5 (he 4 (by decide) (by omega)) (he 5 (by decide) hk) h.live

end MF01.LastGate.ContactLift.Ends.Twins
