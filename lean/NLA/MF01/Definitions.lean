import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Polynomial.Eval.Defs

/-!
# Straight-line programs for the endpoint subproblem of MF-01

The state is the set of *all* free linear combinations available so far.
A multiplication adds just one generator. Both inputs come from the same
state, so the gate count is shared and every prior value remains reusable.
-/

open Polynomial

namespace MF01

/-- All free linear combinations of 1 and X. -/
def initial : Set ℝ[X] :=
  {p | ∃ c d : ℝ, p = C c + C d * X}

/-- Add a single generator to a linear state. -/
def extend (V : Set ℝ[X]) (g : ℝ[X]) : Set ℝ[X] :=
  {p | ∃ r : ℝ, ∃ q ∈ V, p = C r * g + q}

/-- Exactly n product instructions, including any redundant instructions.
    Scalar products are already free as linear combinations. -/
inductive Program : ℕ → Set ℝ[X] → Prop
  | start : Program 0 initial
  | step {n : ℕ} {V : Set ℝ[X]} {f g : ℝ[X]} :
      Program n V → f ∈ V → g ∈ V → Program (n + 1) (extend V (f * g))

/-- At most m nonscalar multiplications and arbitrary real linear combinations. -/
def Realizable (m : ℕ) (p : ℝ[X]) : Prop :=
  ∃ n ≤ m, ∃ V, Program n V ∧ p ∈ V

end MF01
