import NLA.MF01.Shift7

/-! Signed source blocks. Decoding is only a representation change.
All resulting expressions go through the same weight and identity checks. -/
namespace MF01.Whole7

structure Block where
  len : ℕ
  width : ℕ
  bits : ℕ

def unpack (n w : ℕ) : ℕ → ℕ → Terms
  | 0,_ => []
  | k+1,t =>
    let v := (t/4096) % (2^w)
    let c : ℤ := if v%2=0 then (v/2:ℕ) else -((v/2:ℕ):ℤ)
    (decode n (t%4096),c) :: unpack n w k (t/(2^(12+w)))

def blocks (n : ℕ) (l : List Block) : Terms :=
  l.flatMap (fun b => unpack n b.width b.len b.bits)

def planes : (n : ℕ) → List (List Block) → Expr n
  | n, [] => .leaf n []
  | n, l::ls =>
    let base := Expr.leaf n (blocks n l)
    if h : 4 ≤ n then
      .add base (Nat.sub_add_cancel h ▸
        (Expr.mul (planes (n-4) ls) (.leaf 4 [(⟨0,0,0,0,1⟩,1)])))
    else base
termination_by structural _ l => l

end MF01.Whole7
