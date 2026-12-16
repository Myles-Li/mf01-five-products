import NLA.MF01.TriPoly

/-! Exact integer packing along one parameter. A strict bound for the
    sum of absolute coefficients makes signed reconstruction unambiguous. -/

namespace MF01.ZPoly

def size : List ℤ → ℕ
  | [] => 0
  | x::xs => x.natAbs + size xs

lemma size_add (a b : List ℤ) : size (add a b) ≤ size a + size b := by
  induction a generalizing b with
  | nil => simp [size,add]
  | cons a ax ih =>
    cases b with
    | nil => simp [size,add]
    | cons b bx =>
      simp only [add,size]
      have := Int.natAbs_add_le a b
      have := ih bx
      omega

lemma size_scale (a : ℤ) (b : List ℤ) : size (scale a b) = a.natAbs * size b := by
  induction b with
  | nil => simp [size,scale]
  | cons c xs ih =>
    rw [show scale a (c::xs) = a*c :: scale a xs from rfl,size,ih,Int.natAbs_mul,size,mul_add]

lemma size_mul (a b : List ℤ) : size (mul a b) ≤ size a * size b := by
  induction a with
  | nil => simp [size,mul]
  | cons a ax ih =>
    rw [mul,size,add_mul]
    apply (size_add _ _).trans
    rw [size_scale,size,Int.natAbs_zero,zero_add]
    exact Nat.add_le_add_left ih _

lemma atInt_add (r : ℤ) (a b : List ℤ) :
    atInt r (add a b) = atInt r a + atInt r b := by
  induction a generalizing b with
  | nil => simp [atInt,add]
  | cons a ax ih =>
    cases b with
    | nil => simp [atInt,add]
    | cons b bx => simp only [add,atInt,ih]; ring

lemma atInt_scale (r a : ℤ) (b : List ℤ) :
    atInt r (scale a b) = a * atInt r b := by
  induction b with
  | nil => simp [atInt,scale]
  | cons c xs ih =>
    rw [show scale a (c::xs) = a*c :: scale a xs from rfl,atInt,atInt,ih]
    ring

lemma atInt_mul (r : ℤ) (a b : List ℤ) :
    atInt r (mul a b) = atInt r a * atInt r b := by
  induction a with
  | nil => simp [atInt,mul]
  | cons a ax ih =>
    rw [mul,atInt_add,atInt_scale,atInt,atInt,ih]
    ring

lemma zero_of_atInt {r : ℤ} {a : List ℤ}
    (bound : size a < r.natAbs) (hz : atInt r a = 0) : zero a = true := by
  induction a with
  | nil => rfl
  | cons x xs ih =>
    rw [size] at bound
    rw [atInt] at hz
    have he : x = -(r*atInt r xs) := eq_neg_of_add_eq_zero_left hz
    have hv : atInt r xs = 0 := by
      by_contra hn
      have hh := Nat.le_mul_of_pos_right r.natAbs (Int.natAbs_pos.mpr hn)
      rw [he,Int.natAbs_neg,Int.natAbs_mul] at bound
      omega
    simp [zero,he,hv,ih (by omega) hv]

end MF01.ZPoly

namespace MF01.BiPoly

def size : T → ℕ
  | [] => 0
  | x::xs => ZPoly.size x + size xs

def pack (r : ℤ) (a : T) : List ℤ := a.map (ZPoly.atInt r)

lemma size_add (a b : T) : size (add a b) ≤ size a + size b := by
  induction a generalizing b with
  | nil => simp [size,add]
  | cons a ax ih =>
    cases b with
    | nil => simp [size,add]
    | cons b bx =>
      simp only [add,size]
      have := ZPoly.size_add a b
      have := ih bx
      omega

lemma size_scale (a : List ℤ) (b : T) :
    size (b.map (ZPoly.mul a)) ≤ ZPoly.size a * size b := by
  induction b with
  | nil => simp [size]
  | cons c xs ih =>
    rw [List.map_cons,size,size,mul_add]
    exact Nat.add_le_add (ZPoly.size_mul _ _) ih

lemma size_mul (a b : T) : size (mul a b) ≤ size a * size b := by
  induction a with
  | nil => simp [size,mul]
  | cons a ax ih =>
    rw [mul,size,add_mul]
    apply (size_add _ _).trans
    rw [size,ZPoly.size,zero_add]
    exact Nat.add_le_add (size_scale _ _) ih

lemma pack_add (r : ℤ) (a b : T) :
    pack r (add a b) = ZPoly.add (pack r a) (pack r b) := by
  induction a generalizing b with
  | nil => simp [pack,add,ZPoly.add]
  | cons a ax ih =>
    cases b with
    | nil => simp [pack,add,ZPoly.add]
    | cons b bx =>
      simp only [pack,add,List.map_cons,ZPoly.add,ZPoly.atInt_add]
      exact congrArg _ (ih bx)

lemma pack_scale (r : ℤ) (a : List ℤ) (b : T) :
    pack r (b.map (ZPoly.mul a)) = ZPoly.scale (ZPoly.atInt r a) (pack r b) := by
  simp [pack,ZPoly.scale,List.map_map,Function.comp_def,ZPoly.atInt_mul]

lemma pack_mul (r : ℤ) (a b : T) :
    pack r (mul a b) = ZPoly.mul (pack r a) (pack r b) := by
  induction a with
  | nil => simp [pack,mul,ZPoly.mul]
  | cons a ax ih =>
    rw [mul,pack_add,pack_scale,show pack r ([]::mul ax b) = 0::pack r (mul ax b) from rfl,
      ih,show pack r (a::ax) = ZPoly.atInt r a :: pack r ax from rfl,ZPoly.mul]

lemma zero_of_pack {r : ℤ} {a : T}
    (bound : size a < r.natAbs) (hz : ZPoly.zero (pack r a) = true) : zero a = true := by
  induction a with
  | nil => rfl
  | cons x xs ih =>
    rw [size] at bound
    rw [show pack r (x::xs) = ZPoly.atInt r x :: pack r xs from rfl] at hz
    simp only [ZPoly.zero,Bool.and_eq_true,beq_iff_eq] at hz
    rw [zero,ZPoly.zero_of_atInt (by omega : ZPoly.size x < r.natAbs) hz.1,
      ih (by omega) hz.2]
    rfl

end MF01.BiPoly

namespace MF01.TriPoly

def size : T → ℕ
  | [] => 0
  | x::xs => BiPoly.size x + size xs

def pack (r : ℤ) (a : T) : BiPoly.T := a.map (BiPoly.pack r)

lemma size_add (a b : T) : size (add a b) ≤ size a + size b := by
  induction a generalizing b with
  | nil => simp [size,add]
  | cons a ax ih =>
    cases b with
    | nil => simp [size,add]
    | cons b bx =>
      simp only [add,size]
      have := BiPoly.size_add a b
      have := ih bx
      omega

lemma size_scale (a : BiPoly.T) (b : T) :
    size (b.map (BiPoly.mul a)) ≤ BiPoly.size a * size b := by
  induction b with
  | nil => simp [size]
  | cons c xs ih =>
    rw [List.map_cons,size,size,mul_add]
    exact Nat.add_le_add (BiPoly.size_mul _ _) ih

lemma size_mul (a b : T) : size (mul a b) ≤ size a * size b := by
  induction a with
  | nil => simp [size,mul]
  | cons a ax ih =>
    rw [mul,size,add_mul]
    apply (size_add _ _).trans
    rw [size,BiPoly.size,zero_add]
    exact Nat.add_le_add (size_scale _ _) ih

lemma pack_add (r : ℤ) (a b : T) :
    pack r (add a b) = BiPoly.add (pack r a) (pack r b) := by
  induction a generalizing b with
  | nil => simp [pack,add,BiPoly.add]
  | cons a ax ih =>
    cases b with
    | nil => simp [pack,add,BiPoly.add]
    | cons b bx =>
      simp only [pack,add,List.map_cons,BiPoly.add,BiPoly.pack_add]
      exact congrArg _ (ih bx)

lemma pack_scale (r : ℤ) (a : BiPoly.T) (b : T) :
    pack r (b.map (BiPoly.mul a)) = (pack r b).map (ZPoly.mul (BiPoly.pack r a)) := by
  simp [pack,List.map_map,Function.comp_def,BiPoly.pack_mul]

lemma pack_mul (r : ℤ) (a b : T) :
    pack r (mul a b) = BiPoly.mul (pack r a) (pack r b) := by
  induction a with
  | nil => simp [pack,mul,BiPoly.mul]
  | cons a ax ih =>
    rw [mul,pack_add,pack_scale,show pack r ([]::mul ax b) = []::pack r (mul ax b) from rfl,
      ih,show pack r (a::ax) = BiPoly.pack r a :: pack r ax from rfl,BiPoly.mul]

lemma zero_of_pack {r : ℤ} {a : T}
    (bound : size a < r.natAbs) (hz : BiPoly.zero (pack r a) = true) : zero a = true := by
  induction a with
  | nil => rfl
  | cons x xs ih =>
    rw [size] at bound
    rw [show pack r (x::xs) = BiPoly.pack r x :: pack r xs from rfl] at hz
    simp only [BiPoly.zero,Bool.and_eq_true] at hz
    rw [zero,BiPoly.zero_of_pack (by omega : BiPoly.size x < r.natAbs) hz.1,
      ih (by omega) hz.2]
    rfl

def dot : List (T × T) → T
  | [] => []
  | (a,b)::xs => add (mul a b) (dot xs)

def boundDot : List (T × T) → ℕ
  | [] => 0
  | (a,b)::xs => size a * size b + boundDot xs

def packedDot (r : ℤ) : List (T × T) → BiPoly.T
  | [] => []
  | (a,b)::xs => BiPoly.add (BiPoly.mul (pack r a) (pack r b)) (packedDot r xs)

lemma size_dot (l : List (T × T)) : size (dot l) ≤ boundDot l := by
  induction l with
  | nil => exact le_rfl
  | cons x xs ih =>
    obtain ⟨a,b⟩ := x
    rw [dot,boundDot]
    exact (size_add _ _).trans (Nat.add_le_add (size_mul _ _) ih)

lemma pack_dot (r : ℤ) (l : List (T × T)) : pack r (dot l) = packedDot r l := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨a,b⟩ := x
    rw [dot,packedDot,pack_add,pack_mul,ih]

def checkDot (r : ℤ) (l : List (T × T)) : Bool :=
  decide (boundDot l < r.natAbs) && BiPoly.zero (packedDot r l)

lemma checkDot_sound {r : ℤ} {l : List (T × T)} (h : checkDot r l = true) :
    zero (dot l) = true := by
  simp only [checkDot,Bool.and_eq_true,decide_eq_true_eq] at h
  apply zero_of_pack ((size_dot l).trans_lt h.1)
  rw [pack_dot]
  exact h.2

end MF01.TriPoly
