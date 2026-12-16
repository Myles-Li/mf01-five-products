import NLA.MF01.TripleResidual

/-! A simultaneous weighted change of variables for the two local
roots. No division or choice of a fifth root is involved. -/
open Polynomial IsLocalRing
namespace MF01.LastGate.ContactLift.Ends.Triple

structure Jet (R : Type*) where
  a : R
  b : R
  c : R
  d : R
  e : R
  u : R
  v : R
  w : R
  j : R
  k : R
  l : R

namespace Jet
variable {R S : Type*} [CommRing R] [CommRing S]

def change (x : Jet R) (m : R →+* S) : Jet S :=
  ⟨m x.a,m x.b,m x.c,m x.d,m x.e,m x.u,m x.v,m x.w,m x.j,m x.k,m x.l⟩

def Seen (x : Jet R) : Prop :=
  x.l=1 ∨ x.a=1 ∨ x.b=1 ∨ x.c=1 ∨ x.d=1 ∨
    x.u=1 ∨ x.v=1 ∨ x.w=1 ∨ x.j=1 ∨ x.k=1

lemma Seen.map {x : Jet R} (h : x.Seen) (m : R →+* S) : (x.change m).Seen := by
  unfold Seen change
  rcases h with h|h|h|h|h|h|h|h|h|h <;> simp [h]

def q (x : Jet R) (s : R) : ℕ → R
  | 0 => x.e
  | 1 => s^3*x.d
  | 2 => s^6*x.c
  | 3 => s^9*x.b-(s^2*x.a)^2
  | 4 => s^2*x.a
  | 5 => 1
  | _ => 0

def err (x : Jet R) (s : R) : ℕ → R
  | 0 => 3*x.e^2+s^10*x.u
  | 1 => 6*s^3*x.d*x.e+s^8*x.v
  | 2 => s^6*x.w
  | 3 => s^9*x.j
  | 4 => s^12*x.k
  | _ => 0

def conv (u : ℕ → R) (i : ℕ) := ∑ j ∈ Finset.range (i+1), u j*u (i-j)
def p (x : Jet R) (s : R) (i : ℕ) := conv (x.q s) i - x.err s i
def g (x : Jet R) (s : R) := conv (x.p s)

lemma conv_coeff {u : ℕ → R} {Q : R[X]} (hu : ∀ i, Q.coeff i=u i) (i : ℕ) :
    (Q^2).coeff i=conv u i := by
  rw [conv,sq,coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun j k => Q.coeff j*Q.coeff k)]
  simp only [hu]

end Jet

variable {V : ValuationSubring AlgClosureReal} {c : IntegralUnit V 12 14}
variable {f : Frame c} {g : Block f} {r : Roots g} {z : Chart r} {h : Layer z}
local notation "π" => residue V

structure Placed (z : Chart r) (x : Jet V) (s : V) : Prop where
  nz : s≠0
  small : π s=0
  t : z.t=s^3*x.l
  Q : ∀ i, z.Q.coeff i=x.q s i
  err : ∀ i, z.step.coeff i=x.err s i

namespace Placed
variable {x : Jet V} {s : V} (m : Placed z x s)
include m

lemma E : π x.e=z.e := by
  rw [Chart.e,coeff_map,m.Q];rfl

lemma P (i : ℕ) : z.P.coeff i=x.p s i := by
  have he := m.err i
  rw [Chart.step,coeff_sub,Jet.conv_coeff m.Q] at he
  rw [Jet.p,← he];ring

lemma G (i : ℕ) : (z.P^2).coeff i=x.g s i := Jet.conv_coeff m.P i

lemma high (i : ℕ) (hi : i<14) (hl : 10 ≤ i) : x.g s i=0 := by
  have he := X_pow_dvd_iff.mp z.contact i hi
  rwa [coeff_sub,m.G,coeff_eq_zero_of_natDegree_lt (z.gap_degree.trans_le hl),sub_zero] at he

lemma gap (i : ℕ) (hi : i<10) : z.gap.coeff i=x.g s i := by
  rw [Chart.gap,Zoom.coeff_pack,if_pos hi,m.G]

end Placed

end MF01.LastGate.ContactLift.Ends.Triple
