import NLA.MF01.JetSeries19

/-! A complete three-step input certificate for the Frobenius displacement
    of the axial chart. This is also a benchmark for the signed radix. -/

open Polynomial
namespace MF01.JetRadix.Axial
open Expr

structure Tables where
  d : ℤ
  m : Seq
  s : Seq
  b : Seq
  l : Seq
  r17 : Seq
  r21 : Seq
  r25 : Seq

def base : Seq := [[(⟨0,0,0,0⟩,1)],[(⟨19,0,0,1⟩,-2)]]
def atDeg (f : Seq) (n : ℕ) := leaf n (f.getD n [])
def squareRhs (p : Tables) (n : ℕ) :=
  add (scale 0 p.d (part base p.m n))
    (add (scale 17 p.d (atDeg p.r17 n)) (scale 20 1 (part p.b p.l n)))
def skew (p : Tables) (n : ℕ) := add
  (part (coeffs 1 p.b) (coeffs 0 p.l) n) (scale 0 (2*p.d) (atDeg p.r21 n))

def check (p : Tables) (rad n : ℕ) :=
  test rad 26 (part p.s p.s n) (squareRhs p n) &&
  test rad 10 (part p.b p.b n) (scale 0 p.d (atDeg p.s n)) &&
  test rad 1 (scale 0 (2*p.d) (atDeg (coeffs 1 p.l) n)) (skew p n) &&
  test rad 1 (atDeg (coeffs 5 p.l) n) (atDeg p.r25 n)

variable {R : Type*} [CommRing R] (q : R)

noncomputable def value (f : Seq) (n : ℕ) := JetRadix.apply q 0 0 f n
noncomputable def conv (f g : Seq) (n : ℕ) :=
  ∑ i ∈ Finset.range (n+1), value q f i*value q g (n-i)

lemma val_part (f g : Seq) (n : ℕ) :
    atPoint q 0 0 (part f g n)=conv q f g n := eval_part q 0 0 f g n

lemma val_at (f : Seq) (n : ℕ) :
    atPoint q 0 0 (atDeg f n)=value q f n := rfl

lemma val_cut (i : ℕ) (f : Seq) (n : ℕ) :
    value q (coeffs i f) n=C ((value q f n).coeff i) := apply_coeffs q 0 0 f i n

lemma val_base (n : ℕ) : value q base n =
    if n=0 then 1 else if n=1 then C (-2*q)*X^19 else 0 := by
  match n with
  | 0 => simp [value,base,JetRadix.apply,List.getD,JetRadix.eval,val]
  | 1 =>
    simp [value,base,JetRadix.apply,List.getD,JetRadix.eval,val,← C_mul_X_pow_eq_monomial]
    ring
  | i+2 =>
    simp [value,base,JetRadix.apply,List.getD,JetRadix.eval]

structure Entry (p : Tables) (n : ℕ) : Prop where
  sq : ∀ i, i<26 → (conv q p.s p.s n).coeff i =
    (conv q base p.m n*C (p.d:R)+
      (value q p.r17 n*(C (p.d:R)*X^17)+conv q p.b p.l n*X^20)).coeff i
  fourth : ∀ i, i<10 → (conv q p.b p.b n).coeff i =
    (value q p.s n*C (p.d:R)).coeff i
  odd : (value q p.l n).coeff 1*(2*p.d) =
    (∑ i ∈ Finset.range (n+1), (value q p.b i).coeff 1*(value q p.l (n-i)).coeff 0)+
    (value q p.r21 n).coeff 0*(2*p.d)
  last : (value q p.l n).coeff 5=(value q p.r25 n).coeff 0

theorem verified {p : Tables} {rad n : ℕ} (h : check p rad n=true) : Entry q p n := by
  simp only [check,Bool.and_eq_true] at h
  obtain ⟨⟨⟨hs,hb⟩,hk⟩,hl⟩ := h
  constructor
  · intro i hi
    have he := sound q 0 0 hs i hi
    rw [val_part,squareRhs,atPoint,atPoint,eval_scale,eval_scale,eval_scale,
      val_at,val_part,val_part,Int.cast_one,map_one,one_mul,pow_zero,mul_one] at he
    exact he
  · intro i hi
    have he := sound q 0 0 hb i hi
    rw [val_part,eval_scale,val_at,pow_zero,mul_one] at he
    exact he
  · have he := sound q 0 0 hk 0 (by decide)
    rw [skew,atPoint,eval_scale,val_at,val_cut,val_part,eval_scale,val_at,
      pow_zero,mul_one] at he
    simpa only [conv,val_cut,← map_mul C,coeff_C_zero,coeff_add,finsetSum_coeff,
      coeff_mul_C,Int.cast_mul,Int.cast_ofNat] using he
  · have he := sound q 0 0 hl 0 (by decide)
    rwa [val_at,val_at,val_cut,coeff_C_zero] at he

end MF01.JetRadix.Axial
