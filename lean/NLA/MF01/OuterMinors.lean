import NLA.MF01.OuterColumns

/-! Use minors instead of dividing by a pivot, including at the
rank-deficient exterior position. -/
open Polynomial
namespace MF01.LastGate.ContactLift.Outer
open Digits13 Digits13.Form Digits13.Taylor

def top (c : Column) := plane c.top
def high (c : Column) := 2*cf c.l 3-cf octB 7*cf c.l 4
def low (c : Column) := cf c.b 7-cf octB 7*cf c.b 8
def zcol (v : Column → Form) := v valueG*X₂+v valueZ
def du := top valueF*zcol high-zcol top*high valueF
def df := zcol top*high valueU-top valueU*zcol high
def det := top valueU*high valueF-top valueF*high valueU
def scaled (v : Column → Form) := du*v valueU+df*v valueF+det*zcol v
def lc (i : ℕ) := scaled (fun c => cf c.l i)
def ec (i : ℕ) := scaled (fun c => cf c.b i)
def qc (i : ℕ) : Form :=
  match i with
  | 3 => 2*lc 1*lc 2
  | 4 => 2*lc 1*lc 3+lc 2^2
  | 5 => 2*lc 1*lc 4+2*lc 2*lc 3
  | 6 => 2*lc 2*lc 4+lc 3^2
  | 8 => lc 4^2
  | _ => 0

def proj (v : ℕ → Form) (i : ℕ) := v i-v 8*cf octB i
def coords (v : ℕ → Form) : Row → Form
  | .sixth => proj v 6
  | .fifth => proj v 5
  | .skew => 2*proj v 3-cf octB 7*proj v 4
def cross (v w : ℕ → Form) (i j : Row) :=
  coords v i*coords w j-coords v j*coords w i

section
variable {R : Type*} [CommRing R]

lemma cramer {u f a b c i j k : R}
    (h₁ : u*a+f*b+c=0) (h₂ : u*i+f*j+k=0) :
    b*k-c*j=(a*j-b*i)*u ∧ c*i-a*k=(a*j-b*i)*f := by
  constructor
  · linear_combination b*h₂-j*h₁
  linear_combination i*h₁-a*h₂

variable [Nontrivial R] [CharP R 13]
variable {t e u f g : R} {B J A L E : R[X]}
local notation "τ" => at3 t g e
variable (h : System t e u f g B J A L E)
include h

lemma System.linear_rows :
    blend u f g (fun c => τ (top c))=0 ∧
    blend u f g (fun c => τ (high c))=0 ∧
    blend u f g (fun c => τ (low c))=0 := by
  obtain ⟨hz,hl,he⟩ := h.columns
  have h1 := h.linear.skewL
  have h2 := h.linear.skewE
  rw [h.read_oct,hl,read_cf t g e,coeff_combine,coeff_combine] at h1
  rw [h.read_oct,he,read_cf t g e,coeff_combine,coeff_combine] at h2
  refine ⟨hz,?_,?_⟩
  · simp only [blend,high,at3_sub,at3_mul,at3_num _ _ _ 2] at h1 ⊢
    linear_combination h1
  simp only [blend,low,at3_sub,at3_mul] at h2 ⊢
  linear_combination h2

lemma System.pivots : τ du=τ det*u ∧ τ df=τ det*f := by
  obtain ⟨ht,hh,-⟩ := h.linear_rows
  unfold blend at ht hh
  simp only [du,df,det,zcol,at3_sub,at3_add,at3_mul,at3_X₂]
  apply cramer
  · linear_combination ht
  linear_combination hh

lemma System.apply_scale (v : Column → Form) :
    τ (scaled v)=τ det*blend u f g (fun c => τ (v c)) := by
  obtain ⟨hu,hf⟩ := h.pivots
  simp only [scaled,zcol,at3_add,at3_mul,hu,hf,at3_X₂,blend]
  ring

lemma System.final_row : τ (scaled low)=0 := by
  rw [h.apply_scale,h.linear_rows.2.2,mul_zero]

lemma System.coeff_l (i : ℕ) : τ (lc i)=τ det*L.coeff i := by
  rw [lc,h.apply_scale,h.columns.2.1,coeff_combine]

lemma System.coeff_e (i : ℕ) : τ (ec i)=τ det*E.coeff i := by
  rw [ec,h.apply_scale,h.columns.2.2,coeff_combine]

end
end MF01.LastGate.ContactLift.Outer
