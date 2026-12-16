import NLA.MF01.TwinsPureShape

/-! Seven known coefficients suffice for the scale test. The right cubic
is determined afterwards, so it needs no prior divisibility bound. -/
open Polynomial IsLocalRing
namespace MF01.LastGate.ContactLift.Ends.Twins
open Zoom
variable {V : ValuationSubring AlgClosureReal} {c : IntegralUnit V 12 14}
local notation "π" => residue V
variable {f : Frame c} {g : Blocks f} {r : Roots g}
variable {z : Chart r} {H j : ResidueField V} {I Z Q : V[X]} {w : V}
variable {b : ResidueField V}
variable {s v m p q : V} {P U : V[X]} {d : ResidueField V}

variable {δ t : V} {x y : ResidueField V}

lemma Compare.jet {G A M : V[X]} (h : Compare t 8 3 8 G A)
    (ha : A=C δ*M) (i : ℕ) (hi : i≤3) :
    LowJet δ t G i ((M.map π).coeff i) := by
  exact ⟨M.coeff i,by rw [← h.early i hi,ha,coeff_C_mul],(coeff_map _ _).symm⟩

structure SevenLow (z : Chart r) (δ : V) (x y : ResidueField V) : Prop where
  l0 : LowJet δ z.t (z.U^2-z.P) 0 x
  l1 : LowJet δ z.t (z.U^2-z.P) 1 (11*x)
  l2 : LowJet δ z.t (z.U^2-z.P) 2 (61*x)
  l3 : LowJet δ z.t (z.U^2-z.P) 3 (205*x)
  r0 : LowJet δ z.t (z.W^2-z.Q) 0 0
  r1 : LowJet δ z.t (z.W^2-z.Q) 1 0
  r2 : LowJet δ z.t (z.W^2-z.Q) 2 y

lemma SevenLow.change {e a : V} (h : SevenLow z δ x y) (he : δ=e*a) :
    SevenLow z e (π a*x) (π a*y) := by
  refine ⟨AtOrder.change h.l0 he,?_,?_,?_,?_,?_,AtOrder.change h.r2 he⟩
  · rw [mul_left_comm];exact AtOrder.change h.l1 he
  · rw [mul_left_comm];exact AtOrder.change h.l2 he
  · rw [mul_left_comm];exact AtOrder.change h.l3 he
  · simpa only [LowJet,mul_zero] using AtOrder.change h.r0 he
  simpa only [LowJet,mul_zero] using AtOrder.change h.r1 he

lemma SevenLow.read {β : V} (h : SevenLow z δ x y) (hb : z.b=δ*β) :
    C (π β)*f.J.map π=pureDir x y ∧
    AtOrder δ ((z.W^2-z.Q).coeff 3) (-23*x-4*y) := by
  have ht : δ≠0 := fun hz => f.hb (by rw [z.lower,hb,hz,zero_mul,zero_mul])
  have h1 : C z.b*r.lower.T=C δ*(C β*r.lower.T) := by rw [hb,map_mul,mul_assoc]
  have h2 : taylor 1 (C z.b*r.lower.D)=C δ*taylor 1 (C β*r.lower.D) := by
    rw [hb,map_mul C,mul_assoc,taylor_mul,taylor_C]
  let L := (C β*r.lower.T).map π
  let R := (taylor 1 (C β*r.lower.D)).map π
  have dl : L.natDegree<4 :=
    natDegree_map_le.trans_lt ((natDegree_C_mul_le _ _).trans_lt r.lower.degT)
  have dr : R.natDegree<4 := by
    apply natDegree_map_le.trans_lt
    rw [natDegree_taylor];exact (natDegree_C_mul_le _ _).trans_lt r.lower.degD
  have hl : L=C x+C (11*x)*X+C (61*x)*X^2+C (205*x)*X^3 := by
    have e0 : L.coeff 0=x := AtOrder.unique (z.lowL.jet h1 0 (by decide)) h.l0 ht
    have e1 : L.coeff 1=11*x := AtOrder.unique (z.lowL.jet h1 1 (by decide)) h.l1 ht
    have e2 : L.coeff 2=61*x := AtOrder.unique (z.lowL.jet h1 2 (by decide)) h.l2 ht
    have e3 : L.coeff 3=205*x := AtOrder.unique (z.lowL.jet h1 3 (by decide)) h.l3 ht
    ext i
    by_cases hi : i<4
    · interval_cases i <;> simp only [coeff_add,coeff_C_mul,coeff_X,coeff_C,coeff_X_pow,e0,e1,e2,e3] <;> norm_num
    rw [coeff_eq_zero_of_natDegree_lt (dl.trans_le (le_of_not_gt hi)),
      coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (by compute_degree) (by omega : 3 < i))]
  have hr : R=C y*X^2+C (R.coeff 3)*X^3 := by
    have e0 : R.coeff 0=0 := AtOrder.unique (z.lowR.jet h2 0 (by decide)) h.r0 ht
    have e1 : R.coeff 1=0 := AtOrder.unique (z.lowR.jet h2 1 (by decide)) h.r1 ht
    have e2 : R.coeff 2=y := AtOrder.unique (z.lowR.jet h2 2 (by decide)) h.r2 ht
    ext i
    by_cases hi : i<4
    · interval_cases i <;> simp only [coeff_add,coeff_C_mul,coeff_X_pow,e0,e1,e2] <;> norm_num
    rw [coeff_eq_zero_of_natDegree_lt (dr.trans_le (le_of_not_gt hi)),
      coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (by compute_degree) (by omega : 3 < i))]
  unfold L at hl
  change (taylor 1 (C β*r.lower.D)).map π=_ at hr
  rw [Polynomial.map_mul,Polynomial.map_C] at hl
  rw [map_taylor,map_one,Polynomial.map_mul,Polynomial.map_C] at hr
  have hy := congrArg (taylor (-1:ResidueField V)) hr
  simp only [taylor_taylor,neg_add_cancel,taylor_zero,map_add,taylor_mul,taylor_C,taylor_pow,
    taylor_X,map_neg,map_one,← sub_eq_add_neg] at hy
  have hh : C (π β)*f.J.map π=pureDir x y ∧ R.coeff 3= -23*x-4*y := by
    apply pure_shape ((natDegree_C_mul_le _ _).trans f.degreeJ)
    · rw [← hl];exact multiply_condition (π β) r.lowerL
    rw [← hy];exact multiply_condition (π β) r.lowerR
  refine ⟨hh.1,?_⟩
  rw [← hh.2]
  simpa only [LowJet,Nat.sub_self,pow_zero,mul_one] using z.lowR.jet h2 3 le_rfl

end MF01.LastGate.ContactLift.Ends.Twins
