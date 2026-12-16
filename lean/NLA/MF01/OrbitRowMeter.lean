import NLA.MF01.OrbitRowData
import NLA.MF01.OrbitInputMeter

/-! The integer records follow the scalar operations of Extra.finiteRows
    in the same order. A checked reduction follows each finite list. -/
open MF01.ParamCheck
namespace MF01.LastGate.Orbit

def liftR (v : ℕ → Witness) (i : ℕ) := raw (v i).out
def convR (a b : ℕ → Record) (k : ℕ) :=
  sumR (fun i => times (a i) (b (k-i))) (k+1)
def sR (i : ℕ) :=
  minus (powerR 7 (16-i)) (if i≤3 then times (raw L) (powerR 7 (3-i)) else raw [])
def bR (i : ℕ) := powerR 10 (8-i)
def ellR (i : ℕ) :=
  if 1 ≤ i ∧ i≤4 then
    sumR (fun j => times (convR (liftR Svals) (liftR Svals) (12-j))
      (powerR 3 (4-i-j))) (4-i+1)
  else raw []

set_option maxHeartbeats 1400000
theorem okS : valid sR Svals 17=true := by decide +kernel
theorem okB : valid bR Bvals 9=true := by decide +kernel
theorem okL : valid ellR Lvals 5=true := by decide +kernel

def remR (β t : ℕ → Record) (i : ℕ) :=
  minus (t i) (times (t 8) (β i))

def crossR (β t : ℕ → Record) :=
  minus (remR β t 3) (times (raw C) (remR β t 6))

def detR (a b c d : Record) := minus (times a d) (times b c)

def resultantR (a d u b h v : Record) :=
  minus (times (detR a u b v) (detR a u b v))
    (scale 4 (times (detR a d b h) (detR d u h v)))

def selectedR (β j e q : ℕ → Record) :=
  resultantR (remR β j 5) (remR β e 5) (remR β q 5)
    (crossR β j) (crossR β e) (crossR β q)

def finalR :=
  let s := liftR Svals
  let β := liftR Bvals
  let l := liftR Lvals
  selectedR β (fun i => minus (convR β β i) (s i))
    (fun i => minus (convR s s i) (convR β l i)) (convR l l)

theorem okR : approve (times finalR (raw invR)) testR=true := by decide +kernel

end MF01.LastGate.Orbit
