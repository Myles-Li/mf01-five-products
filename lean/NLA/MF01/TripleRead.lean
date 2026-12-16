import NLA.MF01.TripleCircuit
import NLA.MF01.TripleModel

/-! The circuit inputs really are the five low coefficients of Q;
the recovered entries are those of P in any residue field. -/
open Polynomial
namespace MF01.LastGate.ContactLift.Ends.Triple.Cert
open Digits13.Weighted Ix
variable {F : Type*} [Field F] {P Q W : F[X]} {d : F} {m : ℕ}

def point (Q : F[X]) : Ix → F
  | x1 => Q.coeff 4
  | x2 => Q.coeff 3
  | x3 => Q.coeff 2
  | x4 => Q.coeff 1
  | x5 => Q.coeff 0

def Prior (m : ℕ) (Q : F[X]) := ∀ i, (profile i).1<m → point Q i=0

lemma input_eq (h : Prior m Q) (i : Ix) : Expr.ev (point Q) (input m i)=point Q i := by
  unfold input
  split
  · rename_i hi;rw [Expr.ev_zero,h i hi]
  rfl

lemma readQ (h : Model P Q W d) (hv : Prior m Q) (i : ℕ) :
    Expr.ev (point Q) (q m i)=Q.coeff i := by
  by_cases hi : 5 < i
  · obtain ⟨j,rfl⟩ : ∃ j, i=j+6 := ⟨i-6,by omega⟩
    rw [coeff_eq_zero_of_natDegree_lt (h.degQ.le.trans_lt hi)]
    exact Expr.ev_zero _
  interval_cases i <;> simp only [q,input_eq hv,point,h.topQ,Expr.ev_one]

lemma readConv {U : F[X]} {x : Ix → F} {a : ℕ → E}
    (ha : ∀ i, Expr.ev x (a i)=U.coeff i) (i : ℕ) :
    Expr.ev x (conv a i)=(U^2).coeff i := by
  rw [conv,Expr.eval_first,sq,coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun j k => U.coeff j*U.coeff k)]
  simp only [Expr.ev_mul,ha]

lemma highP (h : Model P Q W d) (hv : Prior m Q) (i : ℕ) (hi : 3 < i) :
    Expr.ev (point Q) (conv (q m) i)=P.coeff i := by
  rw [readConv (readQ h hv)]
  exact sub_eq_zero.mp (by rw [← coeff_sub];exact coeff_eq_zero_of_natDegree_lt (h.lower.trans_lt hi))

lemma evaluate (h : Model P Q W d) (i : ℕ) (hi : i<14) : (P^2).coeff i=d*W.coeff i := by
  have he := X_pow_dvd_iff.mp h.gap i hi
  rwa [coeff_sub,coeff_C_mul,sub_eq_zero] at he

lemma vanish (h : Model P Q W d) (i : ℕ) (hi : i<14) (hl : 5 < i) :
    (P^2).coeff i=0 := by
  rw [evaluate h i hi,coeff_eq_zero_of_natDegree_lt (h.maxW.trans_lt hl),mul_zero]

variable [CharP F 13]

omit [CharP F 13] in
lemma ev_six (x : Ix → F) : Expr.ev x (6:E)=6 := Nat.cast_ofNat (n:=6)

lemma read3 (h : Model P Q W d) (hv : Prior m Q) :
    Expr.ev (point Q) (p3 m)=P.coeff 3 := by
  have he := vanish h 13 (by decide) (by decide)
  rw [sq,coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun j k => P.coeff j*P.coeff k)] at he
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,Nat.reduceSub,h.topP,
    coeff_eq_zero_of_natDegree_lt (h.degP.le.trans_lt (by decide : 10<11)),
    coeff_eq_zero_of_natDegree_lt (h.degP.le.trans_lt (by decide : 10<12)),
    coeff_eq_zero_of_natDegree_lt (h.degP.le.trans_lt (by decide : 10<13))] at he
  simp only [p3,ev_six,Expr.ev_mul,Expr.ev_add,
    highP h hv 4 (by decide),
    highP h hv 5 (by decide),
    highP h hv 6 (by decide),
    highP h hv 7 (by decide),
    highP h hv 8 (by decide),
    highP h hv 9 (by decide)]
  linear_combination 6*he-P.coeff 3*(Outer.thirteen (R:=F))

lemma read2 (h : Model P Q W d) (hv : Prior m Q) :
    Expr.ev (point Q) (p2 m)=P.coeff 2 := by
  have he := vanish h 12 (by decide) (by decide)
  rw [sq,coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun j k => P.coeff j*P.coeff k)] at he
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,Nat.reduceSub,h.topP,
    coeff_eq_zero_of_natDegree_lt (h.degP.le.trans_lt (by decide : 10<11)),
    coeff_eq_zero_of_natDegree_lt (h.degP.le.trans_lt (by decide : 10<12))] at he
  simp only [p2,ev_six,Expr.ev_mul,Expr.ev_add,read3 h hv,
    highP h hv 4 (by decide),
    highP h hv 5 (by decide),
    highP h hv 6 (by decide),
    highP h hv 7 (by decide),
    highP h hv 8 (by decide),
    highP h hv 9 (by decide)]
  linear_combination 6*he-P.coeff 2*(Outer.thirteen (R:=F))

lemma read1 (h : Model P Q W d) (hv : Prior m Q) :
    Expr.ev (point Q) (p1 m)=P.coeff 1 := by
  have he := vanish h 11 (by decide) (by decide)
  rw [sq,coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun j k => P.coeff j*P.coeff k)] at he
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,Nat.reduceSub,h.topP,
    coeff_eq_zero_of_natDegree_lt (h.degP.le.trans_lt (by decide : 10<11))] at he
  simp only [p1,ev_six,Expr.ev_mul,Expr.ev_add,read3 h hv,read2 h hv,
    highP h hv 4 (by decide),
    highP h hv 5 (by decide),
    highP h hv 6 (by decide),
    highP h hv 7 (by decide),
    highP h hv 8 (by decide),
    highP h hv 9 (by decide)]
  linear_combination 6*he-P.coeff 1*(Outer.thirteen (R:=F))

lemma read0 (h : Model P Q W d) (hv : Prior m Q) :
    Expr.ev (point Q) (p0 m)=P.coeff 0 := by
  have he := vanish h 10 (by decide) (by decide)
  rw [sq,coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun j k => P.coeff j*P.coeff k)] at he
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,Nat.reduceSub,h.topP] at he
  simp only [p0,ev_six,Expr.ev_mul,Expr.ev_add,read3 h hv,read2 h hv,read1 h hv,
    highP h hv 4 (by decide),
    highP h hv 5 (by decide),
    highP h hv 6 (by decide),
    highP h hv 7 (by decide),
    highP h hv 8 (by decide),
    highP h hv 9 (by decide)]
  linear_combination 6*he-P.coeff 0*(Outer.thirteen (R:=F))

lemma readP (h : Model P Q W d) (hv : Prior m Q) (i : ℕ) :
    Expr.ev (point Q) (p m i)=P.coeff i := by
  by_cases hi : 3 < i
  · obtain ⟨j,rfl⟩ : ∃ j, i=j+4 := ⟨i-4,by omega⟩
    exact highP h hv _ hi
  interval_cases i <;> simp only [p,read0 h hv,read1 h hv,read2 h hv,read3 h hv]

lemma readG (h : Model P Q W d) (hv : Prior m Q) (i : ℕ) :
    Expr.ev (point Q) (g m i)=(P^2).coeff i := readConv (readP h hv) _

end MF01.LastGate.ContactLift.Ends.Triple.Cert
