import NLA.MF01.LastUnit13

/-! A single degree-nine chart for all four remaining pairs at
separated endpoints. The extra contacts are exactly the two divisibilities. -/
open Polynomial
namespace MF01.LastGate
variable {F : Type*} [Field F] {a b : ℕ}

noncomputable def unitPoly (D : F[X]) (θ : F) :=
  X^10*(X-1)^13*D+C θ*X^13

structure Nine (F : Type*) [Field F] (a b : ℕ) where
  D : F[X]
  θ : F
  S : F[X]
  B : F[X]
  L : F[X]
  E : F[X]
  monic : D.Monic
  degree : D.natDegree=9
  left : X^(a-10)∣D
  right : (X-1)^(b-13)∣D+C θ*X^3
  prog : FullRows (unitPoly D θ) S B L E

lemma coprime01 : IsCoprime (X:F[X]) (X-1) := by
  simpa using isCoprime_X_sub_C_of_isUnit_sub (show IsUnit ((0:F)-1) by simp)

lemma one_ne_X : (X-1:F[X])≠0 := by
  simpa using (monic_X_sub_C (1:F)).ne_zero

lemma extra_left (D : F[X]) (θ : F) (ha : 10≤a) (ha' : a≤13) :
    X^a∣unitPoly D θ ↔ X^(a-10)∣D := by
  have hh : (X:F[X])^a∣C θ*X^13 := dvd_mul_of_dvd_right (pow_dvd_pow _ ha') _
  rw [unitPoly,dvd_add_left hh,mul_assoc,show a=10+(a-10) by omega,pow_add,
    mul_dvd_mul_iff_left (pow_ne_zero _ X_ne_zero),show 10+(a-10)-10=a-10 by omega]
  exact ⟨coprime01.pow.dvd_of_dvd_mul_left,fun h => dvd_mul_of_dvd_right h _⟩

variable [CharP F 13]

lemma frob13 : (X-1:F[X])^13=X^13-1 := by
  have : Fact (Nat.Prime 13) := ⟨by decide⟩
  rw [sub_pow_char (p:=13),one_pow]

lemma extra_right (D : F[X]) (θ : F) (hb : 13≤b) (hb' : b≤26) :
    (X-1)^b∣unitPoly D θ-C θ ↔ (X-1)^(b-13)∣D+C θ*X^3 := by
  let f : F[X] := X^10*D+C θ
  let q : F[X] := (X-1)^(b-13)
  have hq : q∣(X-1)^13 := pow_dvd_pow _ (by omega)
  have he : unitPoly D θ-C θ=(X-1)^13*f := by
    unfold unitPoly f
    rw [frob13]
    ring
  have hj : X^3*f=(D+C θ*X^3)+(X-1)^13*D := by
    unfold f
    rw [frob13]
    ring
  have hd : (X-1:F[X])^b=(X-1)^13*q := by
    unfold q
    rw [← pow_add,Nat.add_sub_of_le hb]
  rw [he,hd,mul_dvd_mul_iff_left (pow_ne_zero _ one_ne_X)]
  have heq : q∣f ↔ q∣X^3*f :=
    ⟨fun h => dvd_mul_of_dvd_right h _,coprime01.symm.pow.dvd_of_dvd_mul_left⟩
  rw [heq,hj,dvd_add_left (dvd_mul_of_dvd_left hq _)]

lemma AtUnit.to_nine (c : AtUnit F a b)
    (ha : 10≤a) (ha' : a≤13) (hb : 13≤b) (hb' : b≤26) :
    ∃ d : Nine F a b, d.θ=c.θ ∧ unitPoly d.D d.θ=c.P := by
  have hl : X^10∣c.P-C c.θ*X^13 :=
    dvd_sub ((pow_dvd_pow _ ha).trans c.left)
      (dvd_mul_of_dvd_right (pow_dvd_pow _ (by decide : 10≤13)) _)
  have hr : (X-1)^13∣c.P-C c.θ*X^13 := by
    have hd : (X-1)^13∣c.P-C c.θ := (pow_dvd_pow _ hb).trans c.right
    rw [show c.P-C c.θ*X^13=c.P-C c.θ-C c.θ*(X-1)^13 by rw [frob13];ring]
    exact dvd_sub hd (dvd_mul_left _ _)
  obtain ⟨D,hD⟩ := coprime01.pow.mul_dvd hl hr
  have hm := monic_of_natDegree_le_of_coeff_eq_one 32 c.prog.degP c.prog.topP
  have hp : c.P.natDegree=32 :=
    natDegree_eq_of_le_of_coeff_ne_zero c.prog.degP (by rw [c.prog.topP];exact one_ne_zero)
  have hn : (C c.θ*X^13).natDegree < c.P.natDegree := by
    apply (natDegree_C_mul_le _ _).trans_lt
    rw [hp,natDegree_X_pow];decide
  have hdm := hm.sub_of_left (degree_lt_degree hn)
  have hdn := natDegree_sub_eq_left_of_natDegree_lt hn
  rw [hD] at hdm hdn
  have hx : (X-1:F[X]).Monic := by simpa using monic_X_sub_C (1:F)
  have hf := (monic_X (R:=F)).pow 10 |>.mul (hx.pow 13)
  have hmonic := hf.of_mul_monic_left hdm
  rw [hf.natDegree_mul hmonic,((monic_X (R:=F)).pow 10).natDegree_mul (hx.pow 13),
    natDegree_X_pow,natDegree_pow,show (X-1:F[X]).natDegree=1 from natDegree_X_sub_C 1,hp] at hdn
  have he : unitPoly D c.θ=c.P := (sub_eq_iff_eq_add.mp hD).symm
  refine ⟨⟨D,c.θ,c.S,c.B,c.L,c.E,hmonic,by omega,(extra_left D c.θ ha ha').mp ?_,
    (extra_right D c.θ hb hb').mp ?_,?_⟩,rfl,he⟩
  · rw [he];exact c.left
  · rw [he];exact c.right
  · rw [he];exact c.prog

end MF01.LastGate
