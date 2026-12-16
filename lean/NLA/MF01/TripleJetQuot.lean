import NLA.MF01.TripleJetLow
import NLA.MF01.TripleJetHigh

/-! Monic division of the scaled gap by the actual scaled quintic.
The two subtractions in rows 3 and 4 are made before reduction. -/
namespace MF01.LastGate.ContactLift.Ends.Triple.Jet
variable {R S : Type*} [CommRing R] [CommRing S]

def q3 (x : Jet R) (s : R) := s^5*x.b-x.a^2

def t1 (x : Jet R) (s : R) (u : ℕ → R) :=
  x.a*u 2 + s^5*x.q3 s*u 3 + s^10*x.c*u 4
def t0 (x : Jet R) (s : R) (u : ℕ → R) :=
  x.a*u 1 + s^5*x.q3 s*u 2 + s^10*x.c*u 3 + s^10*x.d*u 4

structure QuotData (x : Jet R) (s : R) (u : ℕ → R) : Prop where
  zero : u 0=x.val5 s - s^5*x.t0 s u
  one : u 1=x.val6 s - s^5*x.t1 s u
  two : u 2=x.val7 s - s^5*x.a*u 3 - s^10*x.q3 s*u 4
  three : u 3=x.val8 s - s^5*x.a*u 4
  four : u 4=x.val9 s

theorem quotient (x : Jet R) (s : R) : ∃ u, x.QuotData s u := by
  let h4 := x.val9 s
  let h3 := x.val8 s - s^5*x.a*h4
  let h2 := x.val7 s - s^5*x.a*h3 - s^10*x.q3 s*h4
  let h1 := x.val6 s - s^5*(x.a*h2+s^5*x.q3 s*h3+s^10*x.c*h4)
  let h0 := x.val5 s - s^5*(x.a*h1+s^5*x.q3 s*h2+s^10*x.c*h3+s^10*x.d*h4)
  let u : ℕ → R := fun i => match i with
    | 0 => h0
    | 1 => h1
    | 2 => h2
    | 3 => h3
    | _ => h4
  exact ⟨u,rfl,rfl,rfl,rfl,rfl⟩

def rem (x : Jet R) (s : R) (u : ℕ → R) : ℕ → R
  | 0 => x.val0 s - x.e*u 0
  | 1 => x.val1 s - x.d*u 0 - x.e*u 1
  | 2 => x.val2 s - x.c*u 0 - x.d*u 1 - x.e*u 2
  | 3 => x.val3 s - x.b*u 0 - x.a^2*x.t0 s u - x.c*u 1 - x.d*u 2 - x.e*u 3
  | 4 => x.val4 s - x.b*u 1 + x.a*(x.q3 s*u 2+s^5*x.c*u 3+s^5*x.d*u 4)
      - 2*x.a^2*x.t1 s u - x.c*u 2 - x.d*u 3 - x.e*u 4
  | _ => 0

def rescale (s : R) (u : ℕ → R) (i : ℕ) := if i<5 then s^(3*i)*u i else 0
def prod (x : Jet R) (s : R) (u : ℕ → R) (i : ℕ) :=
  ∑ j ∈ Finset.range (i+1), x.q s j*rescale s u (i-j)

set_option linter.unusedSimpArgs false in
lemma QuotData.coeff {x : Jet R} {s : R} {u : ℕ → R} (h : x.QuotData s u)
    (i : ℕ) (hi : i<10) :
    x.g s i=x.prod s u i+rescale s (x.rem s u) i := by
  interval_cases i <;>
    simp only [prod,Finset.sum_range_succ,Finset.sum_range_zero,Nat.reduceSub,q,rescale,
      Nat.reduceMul,show (0:ℕ)<5 by decide,show (1:ℕ)<5 by decide,show (2:ℕ)<5 by decide,
      show (3:ℕ)<5 by decide,show (4:ℕ)<5 by decide,Nat.reduceLT,↓reduceIte,
      rem,zero_add,add_zero,zero_mul,mul_zero]
  · rw [row0];ring
  · rw [row1];ring
  · rw [row2];ring
  · linear_combination x.row3 s + (s^2*x.a)^2*h.zero - (s^2*x.a)^2*x.row5 s
  · have h0 := h.zero
    rw [t0,q3] at h0
    rw [q3]
    linear_combination x.row4 s + s^2*x.a*x.row5 s - 2*(s^2*x.a)^2*x.row6 s -
      s^2*x.a*h0 + 2*s^7*x.a^2*h.one
  · have h0 := h.zero
    rw [t0,q3] at h0
    linear_combination x.row5 s - h0
  · have h1 := h.one
    rw [t1,q3] at h1
    linear_combination x.row6 s - s^3*h1
  · have h2 := h.two
    rw [q3] at h2
    linear_combination x.row7 s - s^6*h2
  · linear_combination x.row8 s - s^9*h.three
  · linear_combination x.row9 s - s^12*h.four

end MF01.LastGate.ContactLift.Ends.Triple.Jet
