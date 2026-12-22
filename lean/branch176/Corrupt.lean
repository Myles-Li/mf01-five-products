import Case0
namespace MF01.Fibre
set_option maxHeartbeats 8000000
set_option maxRecDepth 5000
/-- Add one constant term to one multiplier. This still passes the range test. -/
def changed : Table := { cert0 with m0 := {cert0.m0 with code := cert0.m0.code + 1} }
theorem inRange : safe changed.m0=true := by decide +kernel
theorem detects : ¬ Audit 0 19 changed := by
  intro h
  let q := changed
  have hbad : check 1299600 (add (add (add (add (add (add (add (atom 0 zero)
    (mul q.m0 q.j9)) (mul q.m1 q.g18)) (mul q.m2 q.g17)) (mul q.m3 q.g19))
    (mul q.m4 q.k21)) (mul q.m5 q.k25)) (mul (atom 12 zero)
    (mul (mul (mul (atom 1 ⟨0,0,0,0,1⟩) (atom 1 ⟨0,0,0,0,1⟩))
    (atom 1 ⟨19,0,0,0,0⟩)) (factor 0 pz))))=false := by decide +kernel
  exact Bool.noConfusion (h.final.symm.trans hbad)
#print axioms detects
end MF01.Fibre
