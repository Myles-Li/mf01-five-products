import NLA.MF01.ContactLevels

/-! Two explicit interpolants. Their high degrees have been
cancelled integrally, before reducing modulo 13. -/
open Polynomial
namespace MF01.LastGate.ContactLift.Pair
variable {F : Type*} [Field F] {t u x y c : F} {A N : F[X]}

noncomputable def H (F : Type*) [Field F] : F[X] := X^5*(X-1)^6
noncomputable def W (t : F) :=
  base t*X^4*(15-24*X+10*X^2)
noncomputable def Wplus (t : F) :=
  W t-20*X^5*(X-1)^6*C t*(C t-2*(X-1))

lemma W0 : X^5∣W t := by
  refine ⟨(X-1)^3*(X-C (t+1))^2*(15-24*X+10*X^2),?_⟩
  rw [W,base]
  ring

lemma W1 : (X-1)^6∣W t-base t := by
  refine ⟨X*(X-C (t+1))^2*(10*X^3+6*X^2+3*X+1),?_⟩
  rw [W,base]
  ring

lemma V0 : X^5∣Wplus t := by
  apply dvd_sub W0
  exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _) _

lemma V1 : (X-1)^7∣Wplus t-base t := by
  refine ⟨-X*(X-C (t+1))^2*(20*X^3+10*X^2+4*X+1)+20*X^5*(X-1),?_⟩
  rw [Wplus,W,base,map_add,map_one]
  ring

lemma degBase : (base t).natDegree≤6 := by unfold base;compute_degree
lemma degW : (W t).natDegree≤12 := by unfold W base;compute_degree
lemma degV : (Wplus t).natDegree≤12 := by unfold Wplus W base;compute_degree
lemma degHL : (HL F).natDegree=12 := by
  rw [HL,(monic_X.pow 5).natDegree_mul ((show (X-1:F[X]).Monic by
    simpa using monic_X_sub_C (1:F)).pow 7),natDegree_X_pow,deg_right]

lemma line (ha : A.natDegree≤12) (hn : N.natDegree≤12) (hz : A≠0)
    (hh : H F∣A+C u*J F-C c*N) :
    (∃ b : F, Three (H F) (N+C b*HR F) A) ∨ Three (H F) (HR F) A := by
  obtain ⟨Q,hq⟩ := hh
  have hs : (H F).natDegree=11 := by
    rw [H,(monic_X.pow 5).natDegree_mul ((show (X-1:F[X]).Monic by
      simpa using monic_X_sub_C (1:F)).pow 6),natDegree_X_pow,deg_right]
  have h1 : Q.natDegree≤1 := by
    by_cases h0 : Q=0
    · simp [h0]
    have hd : (A+C u*J F-C c*N).natDegree≤12 :=
      (natDegree_sub_le _ _).trans (max_le (natDegree_add_le_of_degree_le ha
        ((natDegree_C_mul_le _ _).trans degreeJ)) ((natDegree_C_mul_le _ _).trans hn))
    rw [hq,natDegree_mul (ne_zero_of_natDegree_gt (by omega : 0<(H F).natDegree)) h0,hs] at hd
    omega
  have he := Q.as_sum_range_C_mul_X_pow' (by omega : Q.natDegree<2)
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,pow_zero,pow_one,mul_one,zero_add] at he
  have hu : A=C (-u)*J F+C (Q.coeff 0)*H F+C (Q.coeff 1)*HR F+C c*N := by
    rw [he,H] at hq
    rw [map_neg,H,HR]
    linear_combination hq
  by_cases hc : c=0
  · right
    exact three_of_eq (x:=-u) (y:=Q.coeff 0) (z:=Q.coeff 1) hz (by simpa [hc] using hu)
  left
  refine ⟨Q.coeff 1/c,three_of_eq (x:=-u) (y:=Q.coeff 0) (z:=c) hz ?_⟩
  rw [hu,mul_add,← mul_assoc (C c),← map_mul,mul_div_cancel₀ _ hc]
  ring

variable [CharP F 13]

lemma interpolate {i : ℕ} (hi : i≤7)
    (hl : X^5∣A-C x*base t) (hr : (X-1)^i∣A+C u-C y*base t)
    (h0 : X^5∣N) (h1 : (X-1)^i∣N-base t) :
    X^5*(X-1)^i∣A+C u*J F-(C (y-x)*N+C x*base t) := by
  apply coprime01.pow.mul_dvd
  · have hJ := (pow_dvd_pow _ (by decide : 5≤6)).trans (hermite_parts (F:=F)).1
    convert dvd_sub (dvd_add hl (dvd_mul_of_dvd_right hJ (C u)))
      (dvd_mul_of_dvd_right h0 (C (y-x))) using 1
    ring
  have hJ := (pow_dvd_pow _ hi).trans (hermite_parts (F:=F)).2
  convert dvd_sub (dvd_add hr (dvd_mul_of_dvd_right hJ (C u)))
    (dvd_mul_of_dvd_right h1 (C (y-x))) using 1
  rw [map_sub]
  ring

end MF01.LastGate.ContactLift.Pair
