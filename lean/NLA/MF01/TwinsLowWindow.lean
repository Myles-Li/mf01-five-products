import NLA.MF01.TwinsThirdProducts

/-! The same exact window also gives the three rows of lowest positive
degree, without dividing the complete quotient by t squared. -/
open Polynomial IsLocalRing
namespace MF01.LastGate.ContactLift.Ends.Twins
open Zoom
variable {V : ValuationSubring AlgClosureReal}
local notation "π" => residue V
variable {S B I Z A D P Q U W K M N : V[X]} {t x y h : V} {k : ℕ}


def shortThree (t : V) (Z : V[X]) (a : ResidueField V) : Prop :=
  AtOrder t (Z.coeff 1) 0 ∧ AtOrder t (Z.coeff 2) a

lemma Window.low_read (a : Window k t S B I Z A D) (hk : 3<k) (ht : π t=0)
    (hx : I.coeff 0=t^2*x) (hy : I.coeff 1=t*y) (hy' : π y=0) (hi : I.map π=0)
    (ha : A^2=P^2+C t*N) (hu : D=U+C t*M) :
    shortThree t Z (π ((P^2).coeff 2)-π (U.coeff 2)*π x) ∧
      AtOrder t (Z.coeff 3-(P^2).coeff 3+U.coeff 3*x+U.coeff 2*y+U.coeff 1*I.coeff 2)
        (π (N.coeff 3)-π (M.coeff 3)*π x) := by
  obtain ⟨E,he,he'⟩ := prepare_quotient ht hx hy hi
  let W := mainThree x y (I.coeff 2)
  let F := M*W+D*E
  have hw : W.map π=C (π x) := by
    unfold W mainThree
    rw [Polynomial.map_add,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_mul,
      Polynomial.map_C,Polynomial.map_C,Polynomial.map_C,hy',← coeff_map,hi,coeff_zero,map_zero,
      zero_mul,zero_mul,add_zero,add_zero]
  have hf : F.map π=M.map π*C (π x) := by
    unfold F;rw [Polynomial.map_add,Polynomial.map_mul,Polynomial.map_mul,he',hw,mul_zero,add_zero]
  have hv : D*(W+C t*E)=U*W+C t*F := by unfold F;rw [hu];ring
  let C₀ := U*W
  let res (i : ℕ) := (P^2).coeff i-C₀.coeff i+t*(N.coeff i-F.coeff i)
  have row (i : ℕ) (h1 : 1 ≤ i) (h3 : i≤3) : Z.coeff i=t^(3-i)*res i := by
    have hh := a.row i h1 (by omega)
    rw [he,mul_left_comm,coeff_C_mul,hv,coeff_add,coeff_C_mul,ha,coeff_add (P^2),coeff_C_mul] at hh
    apply mul_left_cancel₀ (pow_ne_zero (i-1) a.live)
    rw [← mul_assoc,← pow_add,show i-1+(3-i)=2 by omega]
    unfold res C₀;linear_combination hh
  refine ⟨⟨⟨t*res 1,?_,?_⟩,⟨res 2,?_,?_⟩⟩,N.coeff 3-F.coeff 3,?_,?_⟩
  · rw [row 1 le_rfl (by decide),show 3-1=(2:ℕ) by decide,pow_two,mul_assoc]
  · rw [map_mul,ht,zero_mul]
  · rw [row 2 (by decide) (by decide),show 3-2=(1:ℕ) by decide,pow_one]
  · have h2 : π (C₀.coeff 2)=π (U.coeff 2)*π x := by
      unfold C₀;rw [← coeff_map,Polynomial.map_mul,hw,coeff_mul_C,coeff_map]
    unfold res;rw [map_add,map_sub,map_mul,ht,zero_mul,add_zero,h2]
  · rw [row 3 (by decide) le_rfl,Nat.sub_self,pow_zero,one_mul]
    unfold res C₀ W mainThree
    rw [mul_add,mul_add,coeff_add,coeff_add,coeff_mul_C,← mul_assoc U (C y),
      ← mul_assoc U (C (I.coeff 2)),coeff_mul_X,coeff_mul_C,coeff_mul_X_pow _ 2 1,coeff_mul_C]
    ring
  have h3 : π (F.coeff 3)=π (M.coeff 3)*π x := by rw [← coeff_map,hf,coeff_mul_C,coeff_map]
  rw [map_sub,h3]

end MF01.LastGate.ContactLift.Ends.Twins
