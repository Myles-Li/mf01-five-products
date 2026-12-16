import NLA.MF01.PackedClass

/-! Radix certificates for products of truncated reversed polynomials. -/

open Polynomial
namespace MF01.Terms19.Packed

open Expr
abbrev Seq := List Terms

def cert {n : ℕ} (e : Expr n) (f slack : Terms) :=
  matchTest e (plus (data n f) (prod (data n slack) (data 0 [(unit,19)])))

variable {K : Type*} [Field K] (x : Point K)

lemma cert_sound [CharP K 19] {n : ℕ} {e : Expr n} {f slack : Terms}
    (h : cert e f slack = true) : read x f = applyAt x e := by
  have hz : (19:K) = 0 := by exact_mod_cast CharP.cast_eq_zero K 19
  have hs := sound x h
  rw [hs]
  simp [applyAt,read,hz]

def row (f g : Seq) (n : ℕ) : ℕ → Expr n
  | 0 => data n []
  | i+1 => if h : i ≤ n then
    plus ((Nat.add_sub_of_le h) ▸ prod (data i (f.getD i [])) (data (n-i) (g.getD (n-i) [])))
      (row f g n i)
    else data n []

def part (f g : Seq) (n : ℕ) := row f g n (n+1)

lemma recast {n m : ℕ} (h : n=m) (e : Expr n) :
    applyAt x (h ▸ e : Expr m) = applyAt x e := by
  subst m
  rfl

lemma row_eval (f g : Seq) (n j : ℕ) (hj : j ≤ n+1) :
    applyAt x (row f g n j) =
      ∑ i ∈ Finset.range j, read x (f.getD i []) * read x (g.getD (n-i) []) := by
  induction j with
  | zero => simp [row,applyAt,read]
  | succ i ih =>
    rw [row,dif_pos (by omega),applyAt,recast,applyAt,applyAt,applyAt,ih (by omega),
      Finset.sum_range_succ,add_comm]

def describes (f : Seq) (p : K[X]) :=
  ∀ i, i < 20 → read x (f.getD i []) = p.coeff i

def convTest (f g r v : Seq) :=
  (List.range 20).all fun i => cert (part f g i) (r.getD i []) (v.getD i [])

lemma conv_sound [CharP K 19] {f g r v : Seq} {p q : K[X]}
    (h : convTest f g r v = true) (hf : describes x f p) (hg : describes x g q) :
    describes x r (p*q) := by
  simp only [convTest,List.all_eq_true,List.mem_range] at h
  intro i hi
  rw [cert_sound x (h i hi),part,row_eval x _ _ _ _ le_rfl,coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun j k => p.coeff j*q.coeff k) i]
  apply Finset.sum_congr rfl
  intro j hj
  rw [Finset.mem_range] at hj
  rw [hf _ (by omega),hg _ (by omega)]

def p0 : Seq := [[(unit,1)],[(⟨1,0,0,0,0⟩,1)],[(⟨0,1,0,0,0⟩,1)],
    [(⟨0,0,1,0,0⟩,1)],[(⟨0,0,0,1,0⟩,1)],[],[],[],[],[],[],[],[],[(⟨0,0,0,0,1⟩,1)]]

noncomputable def base : K[X] :=
  X^32+C x.y*X^31+C x.z*X^30+C x.w*X^29+C x.a*X^28+C x.b*X^19

lemma base_degree : (base x).natDegree ≤ 32 := by
  dsimp [base]
  compute_degree!

lemma describes_base : describes x p0 (reflect 32 (base x)) := by
  intro i hi
  rw [coeff_reflect,revAt_le (by omega)]
  have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨
      i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨
      i = 17 ∨ i = 18 ∨ i = 19 := by omega
  rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    norm_num [base,p0,unit,read,mon,List.getD,coeff_add,coeff_X_pow,coeff_C_mul_X_pow]

structure PowData where
  p2 : Seq
  p4 : Seq
  p5 : Seq
  p10 : Seq
  v2 : Seq
  v4 : Seq
  v5 : Seq
  v10 : Seq

def PowData.ok (d : PowData) :=
  convTest p0 p0 d.p2 d.v2 && convTest d.p2 d.p2 d.p4 d.v4 &&
    convTest d.p4 p0 d.p5 d.v5 && convTest d.p5 d.p5 d.p10 d.v10

theorem PowData.sound [CharP K 19] (d : PowData) (h : d.ok = true) :
    describes x d.p5 ((reflect 32 (base x))^5) ∧
    describes x d.p10 ((reflect 32 (base x))^10) := by
  simp only [ok,Bool.and_eq_true] at h
  obtain ⟨⟨⟨h2,h4⟩,h5⟩,h10⟩ := h
  have h0 := describes_base x
  have m2 := conv_sound x h2 h0 h0
  have m4 := conv_sound x h4 m2 m2
  have m5 := conv_sound x h5 m4 h0
  have m10 := conv_sound x h10 m5 m5
  rw [show (reflect 32 (base x))^5 =
      ((reflect 32 (base x))*(reflect 32 (base x))) *
        ((reflect 32 (base x))*(reflect 32 (base x))) * (reflect 32 (base x)) by ring,
    show (reflect 32 (base x))^10 =
      (((reflect 32 (base x))*(reflect 32 (base x))) *
        ((reflect 32 (base x))*(reflect 32 (base x))) * (reflect 32 (base x))) *
      (((reflect 32 (base x))*(reflect 32 (base x))) *
        ((reflect 32 (base x))*(reflect 32 (base x))) * (reflect 32 (base x))) by ring]
  exact ⟨m5,m10⟩

end MF01.Terms19.Packed
