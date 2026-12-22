import Lean
open Lean Elab Term
namespace MF01.Fibre.Uni

private partial def packed (b : ByteArray) (i n : Nat) : Nat := Id.run do
  if n ≤ 16 then
    let mut val := 0
    for j in [0:n] do
      val := (val <<< 56) + b[i+n-1-j]!.toNat
    return val
  let m := n / 2
  return packed b i m + (packed b (i+m) (n-m) <<< (56*m))

elab "dense% " path:str : term => do
  let b ← IO.FS.readBinFile path.getString
  unless b.size ≤ 20000 do throwError "unexpected polynomial length"
  for x in b do
    unless x < 13 do throwError "invalid residue"
  return mkRawNatLit (packed b 0 b.size)
end MF01.Fibre.Uni
