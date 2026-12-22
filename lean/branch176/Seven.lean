import Last7
import Normalize
import Case0
import Case2
import Case7
import Case8
import Case9
import Case10
import Case12

namespace MF01.Fibre
open Polynomial
variable {F : Type*} [Field F] [CharP F 13]

theorem consequence {T j : ℕ} {q : Table} (a : Audit T j q)
    {p : Pt F} {S U L E : F[X]} (hz : p.z≠0) (hg : p.g≠0)
    (h : Six (output (T:F) p) S U L E) : extra T p.z=0 :=
  (mul_eq_zero.mp (a.sound (equations h))).resolve_left
    (mul_ne_zero (mul_ne_zero hg hg) (pow_ne_zero j hz))

theorem seven : FibreFree F := by
  intro T p S U L E hz hg h hT
  rcases hT with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact one_ne_zero (consequence checked0 hz hg (by simpa using h.toSix :
      Six (output (↑(0:ℕ)) p) S U L E))
  · exact one_ne_zero (consequence checked2 hz hg (by simpa using h.toSix :
      Six (output (↑(2:ℕ)) p) S U L E))
  · have hx := consequence checked7 hz hg (by simpa using h.toSix :
      Six (output (↑(7:ℕ)) p) S U L E)
    have he : 1+p.z=0 := by
      change (1+p.z)*(1+p.z)=0 at hx
      exact (mul_eq_zero.mp hx).elim id id
    exact cornerImpossible h (eq_neg_of_add_eq_zero_right he) hg
  · exact one_ne_zero (consequence checked8 hz hg (by simpa using h.toSix :
      Six (output (↑(8:ℕ)) p) S U L E))
  · exact one_ne_zero (consequence checked9 hz hg (by simpa using h.toSix :
      Six (output (↑(9:ℕ)) p) S U L E))
  · exact one_ne_zero (consequence checked10 hz hg (by simpa using h.toSix :
      Six (output (↑(10:ℕ)) p) S U L E))
  · exact one_ne_zero (consequence checked12 hz hg (by simpa using h.toSix :
      Six (output (↑(12:ℕ)) p) S U L E))
#print axioms seven
end MF01.Fibre
