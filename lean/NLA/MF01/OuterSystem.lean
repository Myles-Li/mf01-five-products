import NLA.MF01.OuterIdentity
import NLA.MF01.LastProjection
import NLA.MF01.FirstOrder

/-! The second-order system, before using any coefficient tables.
The equations are over a commutative ring, with no field division. -/
open Polynomial
namespace MF01.LastGate.ContactLift.Outer
open Digits13 Digits13.Taylor
variable {R : Type*} [CommRing R]

noncomputable def r8 (e : R) : R[X] :=
  (X-1)^8+2*C e*(X-1)^7-2*C e^2*(X-1)^6
noncomputable def r4 (e : R) : R[X] :=
  (X-1)^4+C e*(X-1)^3+5*C e^2*(X-1)^2
noncomputable def n7 (e : R) : R[X] := (X-1)^7+8*C e^2*(X-1)^5
noncomputable def n6 (e : R) : R[X] :=
  (X-1)^6+8*C e*(X-1)^5+2*C e^2*(X-1)^4
noncomputable def n3 (e : R) : R[X] := (X-1)^3+4*C e*(X-1)^2
noncomputable def n4 (e : R) : R[X] := (X-1)^3+11*C e^2*(X-1)
noncomputable def input (e f g : R) := C f*n7 e+C g*n6 e+n3 e

noncomputable def wedge (B J E : R[X]) (i j : Row) :=
  project B J i*project B E j-project B J j*project B E i

structure System (t e u f g : R) (B J A L E : R[X]) : Prop where
  cube_zero : e^3=0
  visible : e^2≠0
  locus_zero : e^2*locusValue t=0
  octic : B=X^3*r4 e*(X+C t)
  degreeJ : J.natDegree≤6
  degreeA : A.natDegree≤12
  fourth : X^3*r4 e∣J-X^6*(X+C t)^2*n4 e
  eighth : X^6*r8 e∣A+C u*X^13-X^12*(X+C t)^4*input e f g
  equation : A=B*L+E
  linear : TailSpace B L E
  product : ∀ i j, wedge B J E i j*wedge B E (L^2) i j=0

abbrev Tab := List (List ℕ)
abbrev Chart := List Tab
def cf (p : Chart) (i : ℕ) : Form := plane (p.getD i [])
noncomputable def read (t e : R) (p : Chart) : R[X] := at3 (C t) X (C e) (cube p)

lemma read_row (t g e : R) (v : List ℕ) :
    at3 (C t) X (C e) (row v)=C (at3 t g e (row v)) := by
  induction v with
  | nil => simp [row,horner]
  | cons n v ih =>
    have hr : row (n::v)=Form.mono n 0 0 0+Form.X₁*row v := rfl
    rw [hr,at3_add,at3_mul,at3_X₁,ih,at3_add,at3_mul,at3_X₁]
    simp [at3]

lemma read_plane (t g e : R) (p : Tab) :
    at3 (C t) X (C e) (plane p)=C (at3 t g e (plane p)) := by
  induction p with
  | nil => simp [plane,horner]
  | cons v p ih =>
    have hr : plane (v::p)=row v+Form.X₃*plane p := rfl
    rw [hr,at3_add,at3_mul,at3_X₃,read_row t g e,ih,at3_add,at3_mul,at3_X₃,map_add,map_mul]

lemma read_cons (t g e : R) (p : Tab) (l : Chart) :
    read t e (p::l)=C (at3 t g e (plane p))+X*read t e l := by
  have hr : cube (p::l)=plane p+Form.X₂*cube l := rfl
  rw [read,hr,at3_add,at3_mul,at3_X₂,read_plane t g e,read]

lemma read_nil (t e : R) : read t e []=0 := by simp [read,cube,horner]

lemma read_cf (t g e : R) (l : Chart) (i : ℕ) :
    (read t e l).coeff i=at3 t g e (cf l i) := by
  induction l generalizing i with
  | nil => simp [read_nil,cf,List.getD,plane,horner]
  | cons p l ih =>
    rw [read_cons t g e]
    cases i with
    | zero => simp [cf,List.getD]
    | succ i => simp [coeff_add,coeff_X_mul,ih,cf,List.getD]

lemma read_bound (t e : R) (l : Chart) {n : ℕ} (h : l.length≤n+1) :
    (read t e l).natDegree≤n := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  rw [read_cf t 0 e,cf,List.getD,List.getElem?_eq_none (by omega)]
  simp [plane,horner]

end MF01.LastGate.ContactLift.Outer
