import NLA.MF01.BiPoly

/-! Three independent indeterminates. The two coefficient parameters are
    arbitrary real numbers. Polynomial equality is checked over the integers. -/

open Polynomial

namespace MF01.TriPoly

abbrev T := List BiPoly.T

def add : T → T → T
  | [], b => b
  | a, [] => a
  | a::as, b::bs => BiPoly.add a b :: add as bs

def mul : T → T → T
  | [], _ => []
  | a::as, b => add (b.map (BiPoly.mul a)) ([] :: mul as b)

def zero : T → Bool
  | [] => true
  | x::xs => BiPoly.zero x && zero xs

def triple : List ℤ → List ℤ → List ℤ → T
  | x::a, y::b, z::c => [[x,y],[z]] :: triple a b c
  | _,_,_ => []

noncomputable def poly (t u : ℝ) : T → ℝ[X]
  | [] => 0
  | a::as => C ((BiPoly.poly t a).eval u) + X * poly t u as

variable (t u : ℝ)

lemma poly_add (a b : T) : poly t u (add a b) = poly t u a + poly t u b := by
  induction a generalizing b with
  | nil => simp [add,poly]
  | cons a ax ih =>
    cases b with
    | nil => simp [add,poly]
    | cons b bx =>
      simp only [add,poly,ih,BiPoly.poly_add,eval_add,map_add]
      ring

lemma poly_scale (a : BiPoly.T) (b : T) :
    poly t u (b.map (BiPoly.mul a)) = C ((BiPoly.poly t a).eval u) * poly t u b := by
  induction b with
  | nil => simp [poly]
  | cons c xs ih =>
    simp only [List.map_cons,poly,ih,BiPoly.poly_mul,eval_mul,map_mul]
    ring

lemma poly_mul (a b : T) : poly t u (mul a b) = poly t u a * poly t u b := by
  induction a with
  | nil => simp [mul,poly]
  | cons a ax ih =>
    rw [mul,poly_add,poly_scale,poly,poly,ih]
    simp only [BiPoly.poly,eval_zero,map_zero]
    ring

lemma poly_triple (a b c : List ℤ) (h : a.length = b.length) (k : a.length = c.length) :
    poly t u (triple a b c) = ZPoly.poly a + C t * ZPoly.poly b + C u * ZPoly.poly c := by
  induction a generalizing b c with
  | nil =>
    have hb : b = [] := List.length_eq_zero_iff.mp h.symm
    have hc : c = [] := List.length_eq_zero_iff.mp k.symm
    simp [hb,hc,triple,poly,ZPoly.poly]
  | cons a ax ih =>
    cases b with
    | nil => simp at h
    | cons b bx =>
      cases c with
      | nil => simp at k
      | cons c cx =>
        simp only [List.length_cons,Nat.succ.injEq] at h k
        rw [triple,poly,ih _ _ h k]
        simp [BiPoly.poly,ZPoly.poly]
        ring

lemma poly_coeff (a : T) (n : ℕ) :
    (poly t u a).coeff n = (BiPoly.poly t (a.getD n [])).eval u := by
  induction a generalizing n with
  | nil => simp [poly,List.getD,BiPoly.poly]
  | cons c xs ih =>
    cases n with
    | zero => simp [poly,List.getD]
    | succ n =>
      rw [poly,coeff_add,coeff_X_mul,ih,coeff_C]
      simp [List.getD]

lemma poly_zero {a : T} (h : zero a = true) : poly t u a = 0 := by
  induction a with
  | nil => rfl
  | cons c xs ih =>
    simp only [zero, Bool.and_eq_true] at h
    simp [poly,BiPoly.poly_zero t h.1,ih h.2]

lemma coeff_drop (a : T) (d n : ℕ) :
    (poly t u a).coeff (d+n) = (poly t u (a.drop d)).coeff n := by
  induction d generalizing a with
  | zero => simp
  | succ d ih =>
    cases a with
    | nil => simp [poly]
    | cons x xs =>
      rw [Nat.succ_add, poly,coeff_add,coeff_C,coeff_X_mul,ih]
      simp

lemma degree_drop {a : T} {d : ℕ} (h : zero (a.drop (d+1)) = true) :
    (poly t u a).natDegree ≤ d := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro n hn
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (show d+1 ≤ n by omega)
  rw [coeff_drop,poly_zero t u h,coeff_zero]

def residual (A : T) (H G K : List ℤ) : T := add (mul A A) (triple H G K)
def fourth (A B : T) (d : ℤ) : T := add (mul B B) (A.map (BiPoly.mul [[-d]]))

def bezout (W J : T) (H G K : List ℤ) (U V Y Z : BiPoly.T) (k : ℤ) : Bool :=
  let L := [[ZPoly.delta H, ZPoly.delta G], [ZPoly.delta K]]
  BiPoly.zero (BiPoly.add
    (BiPoly.add (BiPoly.add (BiPoly.mul U (W.getD 15 [])) (BiPoly.mul V (W.getD 14 [])))
      (BiPoly.add (BiPoly.mul Y (W.getD 13 [])) (BiPoly.mul Z (J.getD 7 []))))
    (BiPoly.mul [[-k]] L))

def setup (a b : ℕ) (A B : T) (H G K : List ℤ) (d : ℤ) : Bool :=
  let F := ZPoly.mul (ZPoly.pow [1,1] (a-1)) (ZPoly.pow [-1,1] (b-1))
  d != 0 && A.getD 16 [] == [[d]] && B.getD 8 [] == [[d]] &&
  H.length == G.length && H.length == K.length &&
  ZPoly.diff H == ZPoly.scale (-32*d*d) (0::0::F) &&
  ZPoly.diff G == ZPoly.scale (-32*d*d) (0::(F ++ [0])) &&
  ZPoly.diff K == ZPoly.scale (-32*d*d) ((F ++ [0]) ++ [0])

def valid (a b : ℕ) (A B : T) (H G K : List ℤ) (U V Y Z : BiPoly.T) (d k : ℤ) : Bool :=
  let W := residual A H G K
  let J := fourth A B d
  setup a b A B H G K d && k != 0 &&
    zero (W.drop 16) && zero (J.drop 8) && bezout W J H G K U V Y Z k

lemma bezout_sound {W J : T} {H G K : List ℤ} {U V Y Z : BiPoly.T} {k : ℤ}
    (ok : bezout W J H G K U V Y Z k = true) (hk : (k:ℝ) ≠ 0)
    (hw : (poly t u W).natDegree ≤ 12) (hj : (poly t u J).natDegree ≤ 6) :
    (ZPoly.delta H : ℝ) + t * (ZPoly.delta G : ℝ) + u * (ZPoly.delta K : ℝ) = 0 := by
  have h15 := coeff_eq_zero_of_natDegree_lt (show (poly t u W).natDegree < 15 by omega)
  have h14 := coeff_eq_zero_of_natDegree_lt (show (poly t u W).natDegree < 14 by omega)
  have h13 := coeff_eq_zero_of_natDegree_lt (show (poly t u W).natDegree < 13 by omega)
  have h7 := coeff_eq_zero_of_natDegree_lt (show (poly t u J).natDegree < 7 by omega)
  rw [poly_coeff] at h15 h14 h13 h7
  have he := congrArg (Polynomial.eval u) (BiPoly.poly_zero t ok)
  simp only [BiPoly.poly_add,BiPoly.poly_mul,eval_add,eval_mul,h15,h14,h13,h7] at he
  simpa [BiPoly.poly,ZPoly.poly,hk] using he

end MF01.TriPoly
