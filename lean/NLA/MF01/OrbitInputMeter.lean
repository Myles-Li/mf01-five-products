import NLA.MF01.OrbitInputData

/-! Read the two numerators, verify their proposed normalized values,
    and invert the fourth coefficient of the seventh power modulo B. -/
open MF01.ParamCheck
namespace MF01.LastGate.Orbit

def varR := raw [0,1]
def sqR := times varR varR
def denR := plus (raw [-6]) (scale (-2) varR)
def eR :=
  minus (plus
    (times (raw C) (plus (plus (scale 2 varR) (raw C))
      (plus (scale (-2) sqR) (scale 4 (raw D)))))
    (times varR (plus (scale 5 sqR) (scale (-6) (raw D)))))
    (times denR (raw E))
def fR :=
  minus (plus (plus
    (times sqR (plus (minus sqR varR) (plus (scale 3 (raw C)) (scale (-4) (raw D)))))
    (times (raw C) (plus (scale 2 (raw D)) (times (minus (scale 6 varR) (raw [1])) (raw C)))))
    (scale (-2) (times varR (raw D))))
    (times denR (raw F6))

def powerR (n i : ℕ) := entry radix p n i
def byInv4 (i : ℕ) := times (raw inv4) (powerR 7 i)

set_option maxHeartbeats 800000
lemma okE : approve eR testE=true := by decide +kernel
lemma okF : approve fR testF=true := by decide +kernel
lemma ok4 : approve (byInv4 4) test4=true := by decide +kernel
lemma ok17 : approve (byInv4 17) test17=true := by decide +kernel

end MF01.LastGate.Orbit
