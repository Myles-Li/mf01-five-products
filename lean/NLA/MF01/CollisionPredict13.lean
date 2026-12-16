import NLA.MF01.CollisionCombine13

/-! Produce intermediate integer literals. The subsequent equality
is a kernel computation, independent of these convolution algorithms. -/
namespace MF01.Seven.Big
open Digits13.Weighted
namespace Predict

private def powers (k n m : ℕ) : Array ℕ := Id.run do
  let mut prev : Array ℕ := #[1]
  for _ in [:n] do
    let mut out : Array ℕ := #[]
    for j in [:m+1] do
      let mut acc := prev[j]?.getD 0
      for (d,s) in [(2,0),(3,1),(4,39),(5,778),(6,47323),(7,63897)] do
        if d≤j then acc := acc+((prev[j-d]?.getD 0) <<< (k*s))
      out := out.push acc
    prev := out
  return prev

private def sumProd (x y : Array ℕ) (t : ℕ) : ℕ := Id.run do
  let mut a := 0
  for i in [:t+1] do
    if i<x.size && t-i<y.size then
      a := a+x[i]!*y[t-i]!
  return a

private def square (x : Array ℕ) (t : ℕ) : ℕ := Id.run do
  let mut a := 0
  for i in [:t/2+1] do
    if t-i<x.size then
      let u := x[i]!*x[t-i]!
      a := a+(if i+i=t then u else u+u)
  return a

def triple (k : ℕ) : ℕ × ℕ × ℕ := Id.run do
  let w := powers k 7 16
  let mut g := #[]
  for i in [:10] do g := g.push (square w (20+i))
  let p := powers k 3 9
  let mut h := #[]
  for i in [:10] do h := h.push (sumProd g p i)
  let l := h.extract 0 4
  let mut sq := #[]
  for i in [:6] do sq := sq.push (square l i)
  let q2 := sumProd sq p 2
  let q3 := sumProd sq p 3
  let q5 := sumProd sq p 5
  let u := powers k 10 13
  let j2 := 24*u[10]!
  let j3 := 24*u[11]!
  let j5 := 24*u[13]!
  let z := (h[6]!*q3+12*(q2*h[7]!))*j5+(q2*j3+12*(j2*q3))*h[9]!+
    (j2*h[7]!+12*(h[6]!*j3))*q5
  return (g[1]!,h[5]!,z)

open Lean in
elab "tripleDigits" : term => do
  let (a,b,c) := triple 120
  return mkApp4 (mkConst `Prod.mk [.zero,.zero]) (mkConst `Nat)
    (mkApp2 (mkConst `Prod [.zero,.zero]) (mkConst `Nat) (mkConst `Nat))
    (mkRawNatLit a) (mkApp4 (mkConst `Prod.mk [.zero,.zero]) (mkConst `Nat)
      (mkConst `Nat) (mkRawNatLit b) (mkRawNatLit c))

end Predict
end MF01.Seven.Big
