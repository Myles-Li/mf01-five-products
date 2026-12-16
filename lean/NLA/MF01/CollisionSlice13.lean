import NLA.MF01.CollisionData13

/-! Use ordinary kernel-checked equalities to materialize one integer at
a time. The term elaborator only suggests the right hand side of an
equality. No correctness property of the elaborator is used in the proof. -/
namespace MF01.Seven.Big
open Digits13.Weighted

def tapes : ℕ → Table
  | 9 => z9
  | 17 => z17
  | 18 => z18
  | 21 => z21
  | 25 => z25
  | 82 => z82
  | _ => []

def slice (j off count : ℕ) : Block :=
  decode 120 (119-j-7*off) (((tapes j).drop off).take count)

open Lean in
elab "sliceCode" j:num start:num count:num : term => do
  return mkRawNatLit (slice j.getNat start.getNat count.getNat).code

lemma slice_valid {F : Type*} [Field F] (x : Ix → F) (j off len : ℕ)
    {m n : ℕ} (hm : (slice j off len).mass=m) (hn : (slice j off len).code=n) :
    Valid x 120 (119-j-7*off) ⟨m,n⟩ := by
  subst m n
  obtain ⟨y,hy⟩ := decode_good x 120 (119-j-7*off) (((tapes j).drop off).take len)
  exact ⟨y,hy rfl⟩

lemma combine {F : Type*} [Field F] {x : Ix → F} {w : ℕ} {a b : Block} (r : ℕ)
    (ha : Valid x 120 w a) (hb : Valid x 120 (w-7*r) b) (hr : 7*r≤w) :
    Valid x 120 w (Block.join 120 (63897*r) a b) := by
  have hv : (grade x).mon (7*r) (63897*r) (x Ix.x7^r) :=
    ⟨0,0,0,0,0,r,by simp,by simp,by simp⟩
  exact ha.join hb hr hv

end MF01.Seven.Big
