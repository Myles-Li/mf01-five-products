import NLA.MF01.LastSingularB
import NLA.MF01.DepressedVanish

/-! The determinant cannot vanish at a centered sextic with θg ≠ 0.
The equal-value branch has only the even family when g ≠ 0. -/
open Polynomial
namespace MF01.LastGate
open Relations
variable {F : Type*} [Field F] [CharP F 13]
namespace Depressed.Data
variable {U W A G : F[X]} {θ l : F}

theorem gap20 (h : Depressed.Data U W A G θ l) :
    6*θ*(U^5).coeff 20+7*G.coeff 0*(U^5).coeff 19+
      U.coeff 2*θ*(U^5).coeff 18=0 := by
  have hc : Centered U := ⟨h.u,h.next,h.deg⟩
  have he := gaps (hc.driving_quad h.flow).1 1
  rw [mul_comm,quad_prod,if_pos (by decide : 1≤7+13*1),
    if_pos (by decide : 2≤7+13*1)] at he
  exact he

theorem nonsingular (h : Depressed.Data U W A G θ l)
    (ht : θ≠0) (hg : G.coeff 0≠0) :
    delta (U.coeff 2) (G.coeff 0/θ)≠0 := by
  let w := G.coeff 0/θ
  have hw : w≠0 := div_ne_zero hg ht
  have hw' : w*θ=G.coeff 0 := div_mul_cancel₀ _ ht
  intro hz
  have hb : U.coeff 2= -3*w^2 := by
    change -6*w^2-2*U.coeff 2=0 at hz
    apply mul_left_cancel₀ (two_unit13 (F:=F))
    linear_combination -hz
  have hr := h.relations.normal ht
  rw [hb] at hr
  have hs := divide_weight hw hr
  have hc := param_coupled ⟨h.u,h.next,h.deg⟩ hw hb rfl hs
  have hf : 6*(U^5).coeff 20+7*w*(U^5).coeff 19-3*w^2*(U^5).coeff 18=0 := by
    have he := h.gap20
    rw [hb,← hw'] at he
    apply mul_right_cancel₀ ht
    linear_combination he
  exact hs.not_minus_four (ParamCheck.Singular.only (coupled_first hc hw hf)
    (coupled_second hc hw h.c17 h.c18))

theorem determined (h : Depressed.Data U W A G θ l)
    (ht : θ≠0) (hg : G.coeff 0≠0) :
    let w := G.coeff 0/θ
    let b := U.coeff 2
    let c := U.coeff 3
    let d := U.coeff 4
    delta b w≠0 ∧ U.coeff 5=numE b c d w/delta b w ∧
      U.coeff 6=numF b c d w/delta b w := by
  have hd := h.nonsingular ht hg
  obtain ⟨he,hf⟩ := (h.relations.normal ht).solve
  exact ⟨hd,(eq_div_iff hd).mpr ((mul_comm _ _).trans he),
    (eq_div_iff hd).mpr ((mul_comm _ _).trans hf)⟩

theorem even_case (h : Depressed.Data U W A G 0 l) (hg : G.coeff 0≠0) :
    U.coeff 3=0 ∧ U.coeff 5=0 ∧ l=0 ∧
      U.coeff 6= -4*U.coeff 2*U.coeff 4-2*(U.coeff 2)^3 := by
  obtain ⟨he,hf,hd⟩ := h.relations.same hg
  obtain ⟨hc,hl⟩ := h.c_zero_lam hg he hf hd
  exact ⟨hc,by rwa [hc,mul_zero] at he,hl,by simpa only [hc,zero_pow (by decide : 2≠0),
    mul_zero,sub_zero] using hf⟩

end Depressed.Data
end MF01.LastGate
