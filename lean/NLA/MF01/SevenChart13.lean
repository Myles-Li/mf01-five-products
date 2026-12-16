import NLA.MF01.SevenPivot13

/-! A coefficient calculus for the last four rows. The same equations
apply whether the two endpoints have coalesced or not. -/
open Polynomial
namespace MF01.Seven.Chart
open LastGate
variable {F : Type*} [Field F] {a b : ℕ}

noncomputable def conv (x y : ℕ → F) (n : ℕ) :=
  ∑ i ∈ Finset.range (n+1), x i*y (n-i)

def Link (w : F) (k : ℕ) (x : ℕ → F) (P : F[X]) : Prop :=
  ∀ n : ℕ, P.coeff n=x n*w^(k+n)

lemma Link.mul {w : F} {k l : ℕ} {x y : ℕ → F} {P Q : F[X]}
    (h : Link w k x P) (g : Link w l y Q) :
    Link w (k+l) (conv x y) (P*Q) := by
  intro n
  rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => P.coeff i*Q.coeff j),conv,Finset.sum_mul]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hl := Finset.mem_range.mp hi
  rw [h i,g (n-i),mul_mul_mul_comm,← pow_add,show k+i+(l+(n-i))=k+l+n by omega]

lemma Link.powers {w : F} {U P : F[X]} (h : Link w 0 U.coeff P) (n : ℕ) :
    Link w 0 (U^n).coeff (P^n) := by
  induction n with
  | zero =>
    intro i
    by_cases hi : i=0 <;> simp [coeff_one,hi]
  | succ n ih =>
    intro i
    rw [pow_succ,pow_succ]
    have he : conv (U^n).coeff U.coeff i=(U^n*U).coeff i := by
      rw [conv,coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun j l => (U^n).coeff j*U.coeff l)]
    rw [← he]
    exact (ih.mul h) i

structure Scaled (r : Core F a b) (U : F[X]) (w u t : F) : Prop where
  ne : w≠0
  lim : U.natDegree≤7
  inputs : Link w 0 U.coeff r.top
  sep : r.d^13=u*w^13
  value : r.θ=t*w^19

variable (U : F[X]) (u : F)
noncomputable def lam := 7*((U.coeff 1)^13+u)
noncomputable def Y (i : ℕ) :=
  (U^7).coeff i-(if 13 ≤ i then lam U u*(U^7).coeff (i-13) else 0)
noncomputable def W (i : ℕ) := if i≤16 then Y U u i else 0
noncomputable def G (i : ℕ) :=
  conv (W U u) (W U u) (20+i)+(if i=0 then u*U.coeff 7 else 0)
noncomputable def H := conv (G U u) (U^3).coeff
noncomputable def L (i : ℕ) := if i<4 then H U u i else 0
noncomputable def Q := conv (conv (L U u) (L U u)) (U^3).coeff
noncomputable def J (i : ℕ) := -(2*(U^10).coeff (i+8))+
  (if i=5 then (U.coeff 1)^13+lam U u else 0)
noncomputable def row (i : ℕ) : Quad F := ⟨J U u i,H U u (i+4),Q U u i⟩
noncomputable def last : Quad F :=
  ⟨2*J U u 5-3*U.coeff 1*J U u 4,2*H U u 9-3*U.coeff 1*H U u 8,
    2*Q U u 5-3*U.coeff 1*Q U u 4⟩

structure System (t : F) : Prop where
  ninth : (U^10).coeff 9=0
  first : Y U u 17=0
  second : Y U u 18=0
  theta : t= -2*Y U u 19
  quotient : 2*H U u 1+3*U.coeff 1*H U u 0=0
  residue : H U u 5=0
  common : ∃ s v, (s≠0 ∨ v≠0) ∧ (row U u 2).atPair s v=0 ∧
      (row U u 3).atPair s v=0 ∧ (last U u).atPair s v=0

variable {U u} {t w : F} {r : Core F a b}

lemma System.det (h : System U u t) :
    det3 (row U u 2) (row U u 3) (last U u)=0 := by
  obtain ⟨_,_,hn,h2,h3,h5⟩ := h.common
  exact det_zero hn h2 h3 h5

lemma System.res (h : System U u t) : resultant2 (row U u 2) (row U u 3)=0 := by
  obtain ⟨_,_,hn,h2,h3,-⟩ := h.common
  exact resultant_zero hn h2 h3

namespace Scaled
variable [CharP F 13] (h : Scaled r U w u t)
include h

omit [CharP F 13] in
lemma coeff (n i : ℕ) : (r.top^n).coeff i=(U^n).coeff i*w^i := by
  simpa only [zero_add] using h.inputs.powers n i

omit [CharP F 13] in
lemma first : r.top.coeff 1=U.coeff 1*w := by
  simpa only [zero_add,pow_one] using h.inputs 1

lemma half : halfLift r.top r.d=lam U u*w^13 := by
  rw [halfLift,h.first,mul_pow,h.sep,lam]
  apply (div_eq_iff (two_unit13 (F:=F))).mpr
  linear_combination -((U.coeff 1)^13+u)*w^13*(zero13 (F:=F))

lemma Y_eq (i : ℕ) :
    (r.top^7).coeff i-(if 13 ≤ i then halfLift r.top r.d*(r.top^7).coeff (i-13)
      else 0)=Y U u i*w^i := by
  rw [Y,h.coeff]
  split
  · rename_i hi
    rw [h.half,h.coeff,mul_mul_mul_comm (lam U u),← pow_add,Nat.add_sub_of_le hi,sub_mul]
  simp

lemma low : Link w 0 (W U u) (reflect 16 r.S) := by
  intro i
  rw [W,zero_add]
  split
  · rename_i hi
    rw [coeff_reflect,r.s_coeff (by omega),if_neg (by omega : i≠19),add_zero,h.Y_eq]
  rename_i hi
  rw [coeff_eq_zero_of_natDegree_lt (r.flow.deg.trans_lt (by omega)),zero_mul]

end Scaled
end MF01.Seven.Chart
