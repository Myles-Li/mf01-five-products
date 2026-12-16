import NLA.MF01.JetEvenSquareRows19

namespace MF01.JetRadix.Bucket.EvenSquare

open Expr Axial

set_option maxRecDepth 24000
set_option maxHeartbeats 6000000

def restRows (n : ℕ) :=
  fast rad 10 (part data.b data.b n) (scale 0 data.d (atDeg data.s n)) &&
  fast rad 1 (scale 0 (2*data.d) (atDeg (coeffs 1 data.l) n)) (skew data n) &&
  fast rad 1 (atDeg (coeffs 5 data.l) n) (atDeg data.r25 n)

theorem fastRows : ∀ i : Fin 28, restRows i.val=true := by decide +kernel

theorem tested : ∀ i : Fin 28, system.testAt (2^832) i.val=true := by
  intro i
  rw [← System.quick_eq]
  have h := square i
  have g := fastRows i
  simp only [mainRow,restRows,data,rad,Bool.and_eq_true] at h g
  simp only [System.quick,Bool.and_eq_true]
  exact ⟨⟨⟨h,g.1.1⟩,g.1.2⟩,g.2⟩

theorem accepted : system.support false 27 := by
  unfold System.support valid System.normal
  decide +kernel

end MF01.JetRadix.Bucket.EvenSquare
