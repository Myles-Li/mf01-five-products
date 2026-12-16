import NLA.MF01.JetAxial19

/-! Block decoding is used only for storage. The underlying arithmetic
    certificate checks every decoded exponent, signed digit and carry. -/
namespace MF01.JetRadix
open Expr Axial

deriving instance DecidableEq for Mon

structure Block where
  size : ℕ
  width : ℕ
  bits : ℕ

def signed (k : ℕ) : ℤ := if k%2=0 then (k/2:ℕ) else -((k/2:ℕ):ℤ)

def unpack (n w : ℕ) : ℕ → ℕ → Terms
  | 0, _ => []
  | i+1, x => (decode n (x%4096),signed ((x%w)/4096)) :: unpack n w i (x/w)

def load (n : ℕ) (c : Block) := unpack n (2^c.width) c.size c.bits
def blocks (xs : List Block) : Seq := (List.range xs.length).map fun i =>
  load i (xs.getD i ⟨0,0,0⟩)

namespace Axial

def endpoint (d : ℕ) : Seq :=
  (List.range (d+1)).map fun i => [(⟨i,0,0,i⟩,(-2:ℤ)^i*(19:ℕ).choose i)]

def fixed : List ℤ :=
  [82225,-3073950,54347436,-603860400,4725864000,-27667785600,
   125602963200,-452170667520,1308705351525,-3070294656000,5851620403200,
   -9043413350400,11254025502720,-11130354892800,8561811456000,-4946824396800,
   2023700889600,-523781406720,64664371200]

def correction (d : ℕ) (withBeta : Bool) : Seq :=
  (List.range (d+1)).map fun i =>
    (if i=0 then [] else [(⟨i+4,1,0,i-1⟩,fixed.getD (i-1) 0)]) ++
    (if withBeta && i=9 then [(⟨13,0,1,0⟩,1)] else [])

end Axial
end MF01.JetRadix
