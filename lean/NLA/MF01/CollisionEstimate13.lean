import NLA.MF01.CollisionShared17
import NLA.MF01.CollisionPart82x13

/-! Numerical witnesses for intermediate coefficients. Every claimed
cell is separately compared to Expr.run by kernel reduction. -/
namespace MF01.Seven.Big
open Digits13.Weighted Digits13.Weighted.Expr Ix

deriving instance DecidableEq for Cell

def report (f : Expr Ix) := run 120 profile f

theorem report_add (a b : Expr Ix) : report (a+b)=plus (report a) (report b) := rfl
theorem report_mul (a b : Expr Ix) : report (a*b)=times (report a) (report b) := rfl
theorem report_sub (a b : Expr Ix) :
    report (a-b)=plus (report a) (times (report 12) (report b)) := rfl
theorem report_neg (a : Expr Ix) : report (-a)=times (report 12) (report a) := rfl

private def estimate (n m : ℕ) : ℕ := Id.run do
  let mut prev : Array ℕ := #[1]
  for _ in [:n] do
    let mut out : Array ℕ := #[]
    for j in [:m+1] do
      let mut acc := prev[j]?.getD 0
      for (d,s) in [(2,0),(3,1),(4,39),(5,778),(6,47323),(7,63897)] do
        if d≤j then acc := acc+((prev[j-d]?.getD 0) <<< (120*s))
      out := out.push acc
    prev := out
  return prev[m]?.getD 0

open Lean in
elab "powerDigit" n:num m:num : term =>
  return mkRawNatLit (estimate n.getNat m.getNat)

end MF01.Seven.Big
