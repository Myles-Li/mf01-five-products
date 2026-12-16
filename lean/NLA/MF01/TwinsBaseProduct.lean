import NLA.MF01.TwinsBasis

/-! Construct the quadratic from the two actual monic quartics
before reducing. Both clusters are allowed to move independently. -/
open Polynomial IsLocalRing
namespace MF01.LastGate.ContactLift.Ends.Twins
open Zoom
variable {R : Type*} [CommRing R]


lemma fit_linear {P U : R[X]} {t e : R} (he : 4*e=1) (hu : Fits t 4 P U) :
    ∃ a M, P=(X+C (t*a))^4+C (t^2)*M := by
  let N := pack 3 (fun i => U.coeff i*t^(2-i))
  have hx : P=X^4+C (t*U.coeff 3)*X^3+C (t^2)*N := by
    ext i
    rw [hu.coeff,coeff_add,coeff_add,coeff_X_pow,coeff_C_mul_X_pow,coeff_C_mul]
    unfold N
    rw [coeff_pack]
    by_cases hi : 4 < i
    · rw [coeff_eq_zero_of_natDegree_lt (hu.degree.trans_lt hi),
        if_neg (by omega),if_neg (by omega),if_neg (by omega)]
      ring
    interval_cases i <;> norm_num [hu.top] <;> ring
  let a := e*U.coeff 3
  have ha : U.coeff 3=4*a := by unfold a;linear_combination -(U.coeff 3)*he
  refine ⟨a,N-6*C a^2*X^2-4*C t*C a^3*X-C t^2*C a^4,?_⟩
  rw [hx,ha];simp only [map_mul,map_pow,map_ofNat];ring

lemma base_product {P U W L B N : R[X]} {t b e : R}
    (he : 4*e=1) (hU : Fits t 4 P U) (hW : Fits t 4 (taylor 1 L) W)
    (hb : B-P*L=C (b*t^5)*N) :
    ∃ l m T, Basis t B l m T := by
  obtain ⟨a,A,ha⟩ := fit_linear he hU
  obtain ⟨c,D,hc⟩ := fit_linear he hW
  have hL := congrArg (taylor (-1:R)) hc
  rw [taylor_taylor,neg_add_cancel,taylor_zero,map_add,taylor_pow,map_add,
    taylor_X,map_neg,map_one,taylor_C,taylor_mul,taylor_C,← sub_eq_add_neg] at hL
  let L₀ := X+C (t*a)
  let L₁ := X-1+C (t*c)
  let l := -1+t*(a+c)
  let m := t*(a*(t*c-1))
  have hf : quadBase l m=L₀*L₁ := by
    unfold quadBase l m L₀ L₁
    simp only [map_mul,map_neg,map_add,map_sub,map_one];ring
  apply adjust (l:=l) (m:=m) (T:=A*L₁^4+P*taylor (-1) D+C (b*t^3)*N)
    he ⟨a+c,rfl⟩ ⟨a*(t*c-1),rfl⟩
  rw [hf,mul_pow]
  change P=L₀^4+C (t^2)*A at ha
  change L=L₁^4+C (t^2)*taylor (-1) D at hL
  simp only [map_mul,map_pow] at hb ha hL ⊢
  linear_combination hb+P*hL+L₁^4*ha

variable {V : ValuationSubring AlgClosureReal} {c : IntegralUnit V 12 14}
local notation "π" => residue V
variable {f : Frame c} {g : Blocks f} {r : Roots g}

lemma Chart.basis [CharP (ResidueField V) 13] (z : Chart r) :
    ∃ l m T, Basis z.t c.B l m T := by
  obtain ⟨e,he⟩ := ((unit_two V (by decide : 2<13)).pow 2).exists_right_inv
  rw [show (2:V)^2=4 by norm_num] at he
  have hb := r.lower.product
  simp only [z.lower] at hb
  exact base_product he z.fitU z.fitW hb

end MF01.LastGate.ContactLift.Ends.Twins
