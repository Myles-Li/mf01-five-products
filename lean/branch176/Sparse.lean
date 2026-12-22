import Lean
open Lean Elab Term
namespace MF01.Fibre
/-- Little-endian (index*16 + coefficient) in four bytes per nonzero digit.
Elaboration constructs a Nat literal, never a proof of a calculation. -/
private def readWord (b : ByteArray) (k : Nat) : Nat :=
  b[4*k]!.toNat + 256*(b[4*k+1]!.toNat+256*(b[4*k+2]!.toNat+256*b[4*k+3]!.toNat))

private partial def unpackSparse (b : ByteArray) (i n first : Nat) : Nat := Id.run do
  if n == 0 then return 0
  if n == 1 then
    let v := readWord b i
    return (v%16) <<< (56*(v/16-first))
  let m := n/2
  let shift := readWord b (i+m) / 16
  return unpackSparse b i m first + (unpackSparse b (i+m) (n-m) shift <<< (56*(shift-first)))

elab "sparse% " path:str : term => do
  let b ← IO.FS.readBinFile path.getString
  unless b.size % 4 == 0 do throwError "truncated certificate"
  let mut prev := 0
  for i in [0:b.size/4] do
    let v := readWord b i
    unless prev ≤ v/16 && v/16 < 2000000 && 0 < v%16 && v%16 < 13 do
      throwError "invalid or duplicate certificate digit"
    prev := v/16+1
  return mkRawNatLit (unpackSparse b 0 (b.size/4) 0)
end MF01.Fibre
