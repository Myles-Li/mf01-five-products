import NLA.MF01.TripleJetRead
import NLA.MF01.TripleJetColumn

/-! Undo the two local scales by multiplying the coefficient of
degree i by t^i. This is injective, including at ramified places. -/
open Polynomial IsLocalRing
namespace MF01.LastGate.ContactLift.Ends.Triple
open Zoom

variable {V : ValuationSubring AlgClosureReal} {c : IntegralUnit V 12 14}
variable {f : Frame c} {g : Block f} {r : Roots g} {z : Chart r} {h : Layer z}
local notation "π" => residue V


variable {hh : Terminal z h} {x : Jet V} {s : V}

noncomputable def liftFive (y : V) (u : ℕ → V) :=
  taylor (-1:V) (pack 5 (fun i => y^i*u i))

lemma read_five (y : V) (u : ℕ → V) (i : ℕ) :
    atOne (liftFive y u) i=if i<5 then y^i*u i else 0 := by
  rw [atOne,liftFive,taylor_taylor,add_neg_cancel,taylor_zero,coeff_pack]

lemma lift_degree (y : V) (u : ℕ → V) : (liftFive y u).natDegree≤4 := by
  rw [liftFive,natDegree_taylor,natDegree_le_iff_coeff_eq_zero]
  intro i hi;rw [coeff_pack,if_neg (by omega)]

lemma weight_mul (P Q : V[X]) (t : V) (i : ℕ) :
    atOne (P*Q) i*t^i =
      ∑ j ∈ Finset.range (i+1), (atOne P j*t^j)*(atOne Q (i-j)*t^(i-j)) := by
  rw [atOne,taylor_mul,coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun j k => (taylor 1 P).coeff j*(taylor 1 Q).coeff k),Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j hj
  have hj' : j ≤ i := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  rw [atOne,atOne,mul_mul_mul_comm _ (t^j),← pow_add,Nat.add_sub_of_le hj']

lemma weight_U (z : Chart r) (i : ℕ) : atOne r.U i*z.t^i=z.t^5*z.Q.coeff i := by
  rw [atOne,z.second.coeff,mul_assoc,← pow_add]
  by_cases hi : i≤5
  · rw [Nat.sub_add_cancel hi,mul_comm]
  rw [coeff_eq_zero_of_natDegree_lt (z.second.degree.trans_lt (lt_of_not_ge hi)),mul_zero,zero_mul]

lemma weight_T (z : Chart r) (v : V) (hv : f.d=z.t^15*v) (i : ℕ) (hi : i<10) :
    atOne (C v*r.T) i*z.t^i=z.t^5*z.gap.coeff i := by
  have he := z.read_gap i
  rw [hv,atOne] at he
  rw [atOne,taylor_mul,taylor_C,coeff_C_mul]
  apply mul_left_cancel₀ (pow_ne_zero 15 z.live)
  rw [← mul_assoc,← mul_assoc,he,mul_assoc,← pow_add,Nat.sub_add_cancel (by omega),
    ← mul_assoc,← pow_add,mul_comm (z.gap.coeff i)]

namespace Located
variable (m : Located hh x s)
include m

lemma weight {y : V} (hy : x.l*y=1) (u : ℕ → V) (i : ℕ) :
    atOne (liftFive y u) i*z.t^i=Jet.rescale s u i := by
  rw [read_five,Jet.rescale]
  split
  · rw [m.t,mul_pow,pow_mul]
    calc
      _ = (s^3)^i*u i*(x.l*y)^i := by rw [mul_pow];ring
      _ = _ := by rw [hy,one_pow,mul_one]
  rw [zero_mul]

lemma scaled_division {y : V} (hy : x.l*y=1) {u : ℕ → V} (hu : x.QuotData s u)
    (v : V) (hv : f.d=z.t^15*v) :
    C v*r.T=r.U*liftFive y u+C (z.t^5)*liftFive y (x.rem s u) := by
  have hn : (r.U*liftFive y u+C (z.t^5)*liftFive y (x.rem s u)).natDegree≤9 :=
    natDegree_add_le_of_degree_le (natDegree_mul_le_of_le r.degU.le (lift_degree _ _))
      ((natDegree_C_mul_le _ _).trans ((lift_degree _ _).trans (by decide)))
  suffices H : taylor 1 (C v*r.T)=
      taylor 1 (r.U*liftFive y u+C (z.t^5)*liftFive y (x.rem s u)) by
    have he := congrArg (taylor (-1:V)) H
    rwa [taylor_taylor,taylor_taylor,neg_add_cancel,taylor_zero,taylor_zero] at he
  apply Polynomial.ext
  intro i
  by_cases hi : i<10
  · apply mul_right_cancel₀ (pow_ne_zero i z.live)
    rw [show (taylor 1 (C v*r.T)).coeff i=atOne (C v*r.T) i from rfl,weight_T z v hv i hi,
      m.toPlaced.gap i hi,hu.coeff i hi,Jet.prod,map_add,coeff_add,add_mul,
      show (taylor 1 (r.U*liftFive y u)).coeff i=atOne (r.U*liftFive y u) i from rfl,
      weight_mul,taylor_mul,taylor_C,coeff_C_mul,mul_assoc,mul_add,Finset.mul_sum]
    congr 1
    · apply Finset.sum_congr rfl
      intro j _
      rw [weight_U z,m.Q,m.weight hy,mul_assoc]
    exact congrArg (fun a => z.t^5*a) (m.weight hy _ i).symm
  rw [coeff_eq_zero_of_natDegree_lt (by rw [natDegree_taylor]
                                        exact (natDegree_C_mul_le _ _).trans_lt
                                          (r.degT.trans_le (le_of_not_gt hi))),
      coeff_eq_zero_of_natDegree_lt (by rw [natDegree_taylor];exact hn.trans_lt (by omega))]

end Located
end MF01.LastGate.ContactLift.Ends.Triple
