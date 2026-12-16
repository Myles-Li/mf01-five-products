import NLA.MF01.Series19

/-! Certificate interface for x³-free monic quartics in the collision chart. -/

open Polynomial
namespace MF01.Terms19

def p0 : Series :=
  [one 1,[],[(⟨1,0,0,0,0⟩,1)],[(⟨0,1,0,0,0⟩,1)],[(⟨0,0,1,0,0⟩,1)],
    [(⟨0,0,0,1,0⟩,1)],[],[],[],[],[],[],[],[(⟨0,0,0,0,1⟩,1)]]

structure Inputs where
  p2 : Series
  p4 : Series
  p5 : Series
  p10 : Series
  q4 : Form
  q3 : Form
  q2 : Form
  q1 : Form
  e8 : Form
  e7 : Form
  f21 : Form
  f25 : Form

variable {K : Type*} [Field K] (x : Point K)

noncomputable def pol : K[X] :=
  X^32+C x.y*X^30+C x.z*X^29+C x.w*X^28+C x.a*X^27+C x.b*X^19

lemma pol_degree : (pol x).natDegree ≤ 32 := by
  dsimp [pol]
  compute_degree!

lemma pol_low (n : ℕ) (hn : n < 19) : (pol x).coeff n = 0 := by
  have h1 : n ≠ 32 := by omega
  have h2 : n ≠ 30 := by omega
  have h3 : n ≠ 29 := by omega
  have h4 : n ≠ 28 := by omega
  have h5 : n ≠ 27 := by omega
  have h6 : n ≠ 19 := by omega
  simp only [pol,coeff_add,coeff_X_pow,coeff_C_mul_X_pow,if_neg h1,if_neg h2,if_neg h3,
    if_neg h4,if_neg h5,if_neg h6,add_zero]

lemma models_p0 : Models x p0 (reflect 32 (pol x)) 20 := by
  intro i hi
  rw [coeff_reflect,revAt_le (by omega)]
  have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨
      i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨
      i = 17 ∨ i = 18 ∨ i = 19 := by omega
  rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    norm_num [pol,p0,one,unit,eval,atom,mon,List.getD,coeff_add,coeff_X_pow,coeff_C_mul_X_pow]

namespace Inputs

def s (d : Inputs) : Series := (List.range 17).map fun i => d.p10.getD (16-i) []

def b (d : Inputs) (n : ℕ) := d.p5.getD (8-n) []

def g (d : Inputs) (n : ℕ) := prodRow d.s d.s n

def front (d : Inputs) : Bool :=
  prodTest p0 p0 d.p2 && prodTest d.p2 d.p2 d.p4 &&
    prodTest d.p4 p0 d.p5 && prodTest d.p5 d.p5 d.p10 && d.p10.getD 1 [] == []

def quot (d : Inputs) : Bool :=
  eqn (d.g 12) d.q4 &&
  eqn (d.g 11) (d.q3 ++ mul (d.b 7) d.q4) &&
  eqn (d.g 10) (d.q2 ++ mul (d.b 7) d.q3 ++ mul (d.b 6) d.q4) &&
  eqn (d.g 9) (d.q1 ++ mul (d.b 7) d.q2 ++ mul (d.b 6) d.q3 ++ mul (d.b 5) d.q4)

def tail (d : Inputs) : Bool :=
  eqn (d.g 8) (d.e8 ++ mul (d.b 7) d.q1 ++ mul (d.b 6) d.q2 ++ mul (d.b 5) d.q3 ++
    mul (d.b 4) d.q4) &&
  eqn (d.g 7) (d.e7 ++ mul (d.b 6) d.q1 ++ mul (d.b 5) d.q2 ++ mul (d.b 4) d.q3 ++
    mul (d.b 3) d.q4) &&
  eqn d.f21 (mul (one 2) d.q3 ++ neg (mul (d.b 7) d.q4)) &&
  eqn d.f25 (d.e7 ++ neg (mul (d.b 7) d.e8))

structure Multipliers where
  u9 : Form
  u17 : Form
  u18 : Form
  u19 : Form
  u21 : Form
  u25 : Form

def witness (d : Inputs) (u : Multipliers) (target : Mon) : Bool :=
  zero (mul (d.p5.getD 9 []) u.u9 ++ mul (d.p10.getD 17 []) u.u17 ++
    mul (d.p10.getD 18 []) u.u18 ++ mul (d.p10.getD 19 []) u.u19 ++
    mul d.f21 u.u21 ++ mul d.f25 u.u25 ++ [(target,-1)])

end Inputs
end MF01.Terms19
