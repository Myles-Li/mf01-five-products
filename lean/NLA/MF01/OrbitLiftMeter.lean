import NLA.MF01.OrbitLiftData
import NLA.MF01.OrbitInputMeter

open MF01.ParamCheck
namespace MF01.LastGate.Orbit.Lift

def leadR := plus (scale 6 varR) (scale (-4) (raw C))
def midR :=
  plus (plus (scale 19 (times sqR varR)) (scale (-30) (times varR (raw C))))
    (plus (scale (-20) (times sqR (raw C))) (scale (-3) (times (raw C) (raw C))))
def sumR := plus midR (times leadR (plus (raw other) (raw D)))
def ninthR :=
  minus (plus (plus (scale (-5) (times (times sqR varR) (raw C)))
          (scale (-4) (times sqR (raw E))))
      (plus (scale 5 (times (times varR (raw C)) (raw D)))
        (scale 3 (times (times (raw C) (raw C)) (raw C)))))
    (plus (times (raw C) (raw F6)) (times (raw D) (raw E)))
def deR :=
  plus (times denR (minus (raw otherE) (raw E))) (times leadR (minus (raw other) (raw D)))
def dfR :=
  minus (times denR (minus (raw otherF) (raw F6))) (times
    (plus (plus (scale (-2) varR) (scale 2 (raw C))) (scale (-4) sqR))
    (minus (raw other) (raw D)))
def gapR :=
  plus (plus (scale 6 (entry radix p2 5 20)) (scale 7 (entry radix p2 5 19)))
    (times varR (entry radix p2 5 18))

set_option maxHeartbeats 800000
lemma okLead : approve (times leadR (raw invLead)) testLead=true := by decide +kernel
lemma okSum : approve sumR testSum=true := by decide +kernel
lemma okNine : approve ninthR testNine=true := by decide +kernel
lemma okE2 : approve deR testE2=true := by decide +kernel
lemma okF2 : approve dfR testF2=true := by decide +kernel
lemma okGap : approve (times gapR (raw invGap)) testGap=true := by decide +kernel

end MF01.LastGate.Orbit.Lift
