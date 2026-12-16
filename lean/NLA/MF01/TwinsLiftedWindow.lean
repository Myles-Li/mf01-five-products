import NLA.MF01.TwinsFirstProducts

/-! The complete quotient in the magnified contact equation. Its tail
contributes zero to the first correction when the quotient reduces to zero. -/
open Polynomial IsLocalRing
namespace MF01.LastGate.ContactLift.Ends.Twins
open Zoom
variable {V : ValuationSubring AlgClosureReal}
local notation "π" => residue V
variable {S B I Z A D P Q U W K M N : V[X]} {t x y h : V} {k : ℕ}


noncomputable def mainThree (x y c : V) := C x+C y*X+C c*X^2

lemma prepare_quotient (ht : π t=0) (hx : I.coeff 0=t^2*x) (hy : I.coeff 1=t*y)
    (hi : I.map π=0) :
    ∃ E : V[X], I.comp (C t*X)=C (t^2)*(mainThree x y (I.coeff 2)+C t*E) ∧
      E.map π=0 := by
  have hh : X^2∣I-C (I.coeff 0)-C (I.coeff 1)*X := by
    apply X_pow_dvd_iff.mpr
    intro i hi'
    interval_cases i <;> simp [coeff_C]
  obtain ⟨F,hF⟩ := hh
  have he : I=C (I.coeff 0)+C (I.coeff 1)*X+X^2*F := by linear_combination hF
  have hf (i : ℕ) : F.coeff i=I.coeff (i+2) := by
    rw [he]
    simp only [coeff_add,coeff_X_pow_mul,coeff_C_mul,coeff_C,coeff_X,if_neg
      (by omega : i+2≠0),if_neg (by omega : 1≠i+2),mul_zero,zero_add]
  obtain ⟨N,hN,hn⟩ := shrink_first ht F
  refine ⟨X^2*N,?_,?_⟩
  · have ha := congrArg (fun Q : V[X] => Q.comp (C t*X)) he
    simp only [add_comp,mul_comp,pow_comp,X_comp,C_comp,hN,hf 0,hx,hy] at ha
    rw [ha,mainThree];simp only [map_mul,map_pow];ring
  rw [Polynomial.map_mul,hn,hf,← coeff_map,hi,coeff_zero,map_zero,zero_mul,mul_zero]

lemma main_rows (x y c : V) (hd : U.natDegree≤4) (hu : U.coeff 4=1) :
    (U*mainThree x y c).coeff 5=y+U.coeff 3*c ∧
    (U*mainThree x y c).coeff 6=c := by
  have h5 := coeff_eq_zero_of_natDegree_lt (hd.trans_lt (by decide : 4<5))
  have h6 := coeff_eq_zero_of_natDegree_lt (hd.trans_lt (by decide : 4<6))
  simp only [mainThree,mul_add,← mul_assoc U (C y),← mul_assoc U (C c),
    coeff_add,coeff_mul_C,coeff_mul_X,coeff_mul_X_pow _ 2 3,coeff_mul_X_pow _ 2 4,hu,h5,h6]
  constructor <;> ring

lemma Window.lifted (a : Window k t S B I Z A D) (ht : π t=0)
    (hx : I.coeff 0=t^2*x) (hy : I.coeff 1=t*y) (hy' : π y=0) (hi : I.map π=0)
    (ha : A^2=P^2+C t*N) (hu : D=U+C t*M) :
    ∃ F : V[X], F.map π=M.map π*C (π x) ∧
      ∀ i, 4 ≤ i → i<k → (P^2).coeff i=(U*mainThree x y (I.coeff 2)).coeff i+
        t*(F.coeff i-N.coeff i+t^(i-4)*Z.coeff i) := by
  obtain ⟨E,he,he'⟩ := prepare_quotient ht hx hy hi
  let W := mainThree x y (I.coeff 2)
  let F := M*W+D*E
  have hw : W.map π=C (π x) := by
    unfold W mainThree
    rw [Polynomial.map_add,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_mul,
      Polynomial.map_C,Polynomial.map_C,Polynomial.map_C,hy',← coeff_map,hi,coeff_zero,map_zero,
      zero_mul,zero_mul,add_zero,add_zero]
  refine ⟨F,?_,?_⟩
  · unfold F
    rw [Polynomial.map_add,Polynomial.map_mul,Polynomial.map_mul,he',hw,mul_zero,add_zero]
  intro i hlo hhi
  have hv : D*(W+C t*E)=U*W+C t*F := by unfold F;rw [hu];ring
  have hh := a.row i (by omega) hhi
  rw [he,mul_left_comm,coeff_C_mul,hv,coeff_add,coeff_C_mul,ha,coeff_add (P^2),coeff_C_mul,
    show i-1=3+(i-4) by omega,pow_add] at hh
  apply mul_left_cancel₀ (pow_ne_zero 2 a.live)
  unfold W at hh
  linear_combination -hh

end MF01.LastGate.ContactLift.Ends.Twins
