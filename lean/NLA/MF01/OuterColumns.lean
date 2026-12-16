import NLA.MF01.OuterMonic

/-! Read the four coefficient columns by monic interpolation.
The term in degree 13 is kept until its coefficient is forced to
vanish by the actual degree bound. -/
open Polynomial
namespace MF01.LastGate.ContactLift.Outer
open Digits13 Digits13.Taylor

variable {R : Type*} [CommRing R] {t e u f g : R} {B J A L E : R[X]}

def blend (u f g : R) (v : Column → R) :=
  u*v valueU+f*v valueF+g*v valueG+v valueZ

noncomputable def combine (t e u f g : R) (v : Column → Chart) :=
  blend (C u) (C f) (C g) (fun c => read t e (v c))

def lead (t e u f g : R) := blend u f g (fun c => at3 t g e (plane c.top))

lemma coeff_combine (t e u f g : R) (v : Column → Chart) (i : ℕ) :
    (combine t e u f g v).coeff i=blend u f g (fun c => at3 t g e (cf (v c) i)) := by
  simp only [combine,blend,coeff_add,coeff_C_mul,read_cf t g e]

lemma deg_combine (t e u f g : R) (v : Column → Chart) (n : ℕ)
    (h : ∀ c w q, Verified c w q → (v c).length≤n+1) :
    (combine t e u f g v).natDegree≤n := by
  exact natDegree_add_le_of_degree_le (natDegree_add_le_of_degree_le
    (natDegree_add_le_of_degree_le
      ((natDegree_C_mul_le _ _).trans (read_bound _ _ _ (h _ _ _ valueU_ok)))
      ((natDegree_C_mul_le _ _).trans (read_bound _ _ _ (h _ _ _ valueF_ok))))
    ((natDegree_C_mul_le _ _).trans (read_bound _ _ _ (h _ _ _ valueG_ok))))
    (read_bound _ _ _ (h _ _ _ valueZ_ok))

lemma zero_combine (t e u f g : R) : (combine t e u f g Column.l).coeff 0=0 := by
  have hz (c w q) (h : Verified c w q) : at3 t g e (cf c.l 0)=0 := by
    rw [cf,h.2.2.1]
    simp [plane,horner]
  rw [coeff_combine,blend]
  rw [hz _ _ _ valueU_ok,hz _ _ _ valueF_ok,hz _ _ _ valueG_ok,hz _ _ _ valueZ_ok]
  ring

variable [CharP R 13]

lemma Verified.read_col {c : Column} {w : Form} {q : Chart} (hc : Verified c w q)
    (he : e^3=0) (hb : B=read t e octB) (g : R) :
    B*read t e c.l+read t e c.b+C (at3 t g e (plane c.top))*X^13+
      X^6*r8 e*read t e q=at3 (C t) X (C e) w := by
  have h := hc.2.2.2.eq (C t) X (C e) (by rw [← map_pow,he,map_zero])
  rw [hb,r8]
  simp only [columnValue,V8,Y,at3_add,at3_mul,at3_sub,at3_pow,at3_X₂,at3_X₃,
    at3_one,at3_num _ _ _ 2,read_plane t g e] at h
  exact h

lemma table_congruent (he : e^3=0) (hb : B=read t e octB) (u f g : R) :
    X^6*r8 e∣X^12*(X+C t)^4*input e f g-C u*X^13-
      (B*combine t e u f g Column.l+combine t e u f g Column.b+C (lead t e u f g)*X^13) := by
  refine ⟨C u*read t e valueUQ+C f*read t e valueFQ+C g*read t e valueGQ+read t e valueZQ,?_⟩
  have h1 := valueU_ok.read_col he hb g
  have h2 := valueF_ok.read_col he hb g
  have h3 := valueG_ok.read_col he hb g
  have h4 := valueZ_ok.read_col he hb g
  simp only [Y,Z,S7,S6,S3,at3_add,at3_sub,at3_mul,at3_pow,at3_X₂,at3_X₃,at3_X₁,at3_one,
    at3_neg,at3_num _ _ _ 8,at3_num _ _ _ 2,at3_num _ _ _ 4] at h1 h2 h3 h4
  simp only [combine,lead,blend,map_add,map_mul,input,n7,n6,n3]
  linear_combination -C u*h1-C f*h2-C g*h3-h4

variable [Nontrivial R]

lemma System.columns (h : System t e u f g B J A L E) :
    lead t e u f g=0 ∧ L=combine t e u f g Column.l ∧ E=combine t e u f g Column.b := by
  obtain ⟨hm,hd⟩ := h.monicB
  have hl := deg_combine t e u f g Column.l 4 (fun _ _ _ h => h.1)
  have hb := deg_combine t e u f g Column.b 8 (fun _ _ _ h => h.2.1)
  have hp : (B*combine t e u f g Column.l+combine t e u f g Column.b).natDegree≤12 :=
    natDegree_add_le_of_degree_le (natDegree_mul_le.trans (by omega)) (hb.trans (by decide))
  have he : A=B*combine t e u f g Column.l+combine t e u f g Column.b+C (lead t e u f g)*X^13 := by
    have hdv := dvd_add h.eighth (table_congruent h.cube_zero h.read_oct u f g)
    apply agree ((monic_X.pow 6).mul (mono8 e).1) (n:=13) _ (h.degreeA.trans (by decide))
    · exact natDegree_add_le_of_degree_le (hp.trans (by decide))
        ((natDegree_C_mul_le _ _).trans (natDegree_X_pow 13).le)
    · convert hdv using 1
      ring
    rw [(monic_X.pow 6).natDegree_mul (mono8 e).1,natDegree_X_pow,(mono8 e).2]
    decide
  have hz := congrArg (fun p : R[X] => p.coeff 13) he
  rw [coeff_eq_zero_of_natDegree_lt (h.degreeA.trans_lt (by decide : 12<13)),
    coeff_add,coeff_eq_zero_of_natDegree_lt (hp.trans_lt (by decide : 12<13)),
    coeff_C_mul_X_pow,if_pos rfl,zero_add] at hz
  rw [← hz,map_zero,zero_mul,add_zero,h.equation] at he
  exact ⟨hz.symm,recover_split hm hd h.linear.degE hb h.linear.zeroL (zero_combine t e u f g) he⟩

end MF01.LastGate.ContactLift.Outer
