import Finish
import Mathlib.Data.ZMod.Basic

/-! Interface to the polynomial matrix computation in FULL176.
No entry of M or V is asserted here. The two inputs are kept separate
so that a future certificate checker can be developed independently
of the derivation of the evaluation column. -/
namespace MF01.Fibre.Matrix176
open Polynomial LastGate Uni IsLocalRing
set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
variable {F : Type*} [Field F] [CharP F 13]
abbrev R := (ZMod 13)[X]
abbrev Row := Fin 2342 → R
abbrev Mat := Fin 2098 → Row

noncomputable def specialize (x : F) : R →+* F :=
  eval₂RingHom (ZMod.castHom (dvd_refl 13) F) x

lemma atX (x : F) : specialize x X=x := eval₂_X _ _

noncomputable def digits : ℕ → ℕ → R
  | 0,_ => 0
  | k+1,n => (↑(n%B):R)+X*digits k (n/B)
/-- Keep the kernel from expanding 20000 nested Horner steps during
definitional comparisons. The stored equality fixes the length exactly. -/
opaque width : {n : ℕ // n=20000} := ⟨20000,rfl⟩
noncomputable def long (n : ℕ) : R := digits width.val n
noncomputable def short : List ℕ → R
  | [] => 0
  | n::ns => (n:R)+X*short ns

lemma atDigits (x : F) (k n : ℕ) :
    specialize x (digits k n)=Uni.value x k n := by
  induction k generalizing n with
  | zero => simp only [digits,map_zero,Uni.value]
  | succ k ih => rw [digits,map_add,map_natCast,map_mul,atX,ih,Uni.value]
lemma atLong (x : F) (n : ℕ) : specialize x (long n)=val x n := by
  rw [long,width.property]
  exact atDigits x 20000 n
lemma atShort (x : F) (l : List ℕ) : specialize x (short l)=horner x l := by
  induction l with
  | nil => simp only [short,map_zero,horner]
  | cons n l ih => rw [short,map_add,map_natCast,map_mul,atX,ih,horner]

/-- Rows in s = T-1, after the shift in the polynomial matrix checker. -/
structure Presentation where
  M : Mat
  b : Fin 6 → Row

def InSpan (M : Mat) (w : Row) :=
  ∃ v : Fin 2098 → R, ∀ j, w j = ∑ i, v i * M i j

noncomputable def W (q : Presentation) (i : Fin 6) (h : List ℕ) (c : ℕ) : Row :=
  fun j => short h*q.b i j - long c*q.b 0 j

/-- Six symbolic rows of VM=W. No restriction on the degree of V is needed. -/
structure Certified (q : Presentation) : Prop where
  base : InSpan q.M (fun j => long baseRow*q.b 0 j)
  z : InSpan q.M (W q 1 H0 right0)
  c : InSpan q.M (W q 2 H1 right1)
  d : InSpan q.M (W q 3 H2 right2)
  e : InSpan q.M (W q 4 H3 right3)
  g : InSpan q.M (W q 5 H4 right4)

noncomputable def atRow (x : F) (r : Row) : Fin 2342 → F := fun j => specialize x (r j)
noncomputable def atM (x : F) (M : Mat) : Fin 2098 → Fin 2342 → F :=
  fun i => atRow x (M i)

lemma InSpan.eval {M : Mat} {w : Row} (h : InSpan M w) (x : F) :
    SpanRow (atM x M) (atRow x w) := by
  obtain ⟨v,hv⟩ := h
  refine ⟨fun i => specialize x (v i),fun j => ?_⟩
  simp only [atM,atRow,hv,map_sum,map_mul]

/-- The evaluation column, including the non-unit common factor. -/
structure Column (q : Presentation) (T : F) (p : Pt F) where
  y : Fin 2342 → F
  null : ∀ i, dot (atM (T-1) q.M i) y=0
  base : dot (atRow (T-1) (q.b 0)) y=p.g*p.z^16
  z : dot (atRow (T-1) (q.b 1)) y=p.g*p.z^16*p.z
  c : dot (atRow (T-1) (q.b 2)) y=p.g*p.z^16*p.c
  d : dot (atRow (T-1) (q.b 3)) y=p.g*p.z^16*p.d
  e : dot (atRow (T-1) (q.b 4)) y=p.g*p.z^16*p.e
  g : dot (atRow (T-1) (q.b 5)) y=p.g*p.z^16*p.g

attribute [local irreducible] long Uni.val digits Uni.value
variable {q : Presentation} {T : F} {p : Pt F}

lemma evalBase {x : F} {M : Mat} {r : Row} {a : R} {v : F}
    (he : specialize x a=v) (h : InSpan M (fun j => a*r j)) :
    SpanRow (atM x M) (fun j => v*atRow x r j) := by
  have hw := h.eval x
  have e : atRow x (fun j => a*r j)=(fun j => v*atRow x r j) := by
    funext j
    simp only [atRow,map_mul,he]
  rw [e] at hw
  exact hw

lemma evalPair {x : F} {M : Mat} {r t : Row} {a b : R} {h c f w : F} {y : Fin 2342 → F}
    (ha : specialize x a=h) (hb : specialize x b=c) (ht : dot (atRow x t) y=w*f)
    (hs : InSpan M (fun j => a*t j-b*r j)) : solvedRow (atM x M) (atRow x r) y w h c f := by
  refine ⟨_,ht,?_⟩
  have hw := hs.eval x
  have e : atRow x (fun j => a*t j-b*r j)=(fun j => h*atRow x t j-c*atRow x r j) := by
    funext j
    simp only [atRow,map_sub,map_mul,ha,hb]
  rw [e] at hw
  exact hw

lemma applyW {i : Fin 6} {l : List ℕ} {c : ℕ} {f : F} (col : Column q T p)
    (ht : dot (atRow (T-1) (q.b i)) col.y = p.g*p.z^16*f)
    (hs : InSpan q.M (W q i l c)) :
    solvedRow (atM (T-1) q.M) (atRow (T-1) (q.b 0)) col.y (p.g*p.z^16)
      (horner (T-1) l) (val (T-1) c) f :=
  evalPair (atShort (T-1) l) (atLong (T-1) c) ht hs

noncomputable def instantiate (cert : Certified q) (col : Column q T p) :
    RowWitness T p where
  M := atM (T-1) q.M
  y := col.y
  r := atRow (T-1) (q.b 0)
  eval := col.base
  null := col.null
  base := evalBase (atLong (T-1) baseRow) cert.base
  z := applyW col col.z cert.z
  c := applyW col col.c cert.c
  d := applyW col col.d cert.d
  e := applyW col col.e cert.e
  g := applyW col col.g cert.g

theorem obstruction {S B L E : F[X]} (hz : p.z≠0) (hg : p.g≠0)
    (h : FullRows (output T p) S B L E) (cert : Certified q) : ¬Nonempty (Column q T p) :=
  fun ⟨col⟩ => noRows hz hg h ⟨instantiate cert col⟩

/-- The second independent input. It can be proved using the high equations
alone. No information from the three final quadratic rows is required here. -/
def Presents (q : Presentation) (K : Type*) [Field K] [CharP K 13] : Prop :=
  ∀ (t : K) (a : Pt K) (s b l : ℕ → K), a.z≠0 → a.g≠0 → Regular t →
    General.Eqns t a s b l → Nonempty (Column q t a)

theorem bridge (cert : Certified q) (pr : Presents q F) : RecoveryBridge F := by
  intro t a S B L E hz hg h reg
  obtain ⟨col⟩ := pr t a _ _ _ hz hg reg (General.equations h.toSix)
  exact (instantiate cert col).recover hz hg

/-- The statement explicitly conditional on both remaining array obligations. -/
def Degenerate : Prop :=
  ∃ V : ValuationSubring AlgClosureReal, CharP (ResidueField V) 13 ∧
    ∃ (c : LocalData V 11 16) (r : Core (ResidueField V) 11 16),
      r.θ=0 ∧ OpenFilter r ∧ shape 11 16 r.top r.d r.θ ∧ tests r.top r.d r.θ ∧
      split13 r ∧ restriction r ∧ (r.top.natDegree=7 → Seven.Solvable r.top) ∧
      ((r.d=0 ∧ residue V c.z=0 ∧ universal r.d r.θ r.D=c.P.map (residue V) ∧
        r.θ=0 ∧ (r.top.natDegree≤6 ∨ (r.top.natDegree=7 ∧ Seven.Reduced r))) ∨
       (r.d=1 ∧ residue V c.z≠0 ∧ r.θ=2*residue V c.t*((2*residue V c.z)⁻¹)^32 ∧
        ∃ u : IntegralUnit V 11 16, r.θ=residue V u.θ ∧
          universal r.d r.θ r.D=u.P.map (residue V)))

theorem restrict176 (cert : Certified q)
    (pr : ∀ (V : ValuationSubring AlgClosureReal) [CharP (ResidueField V) 13],
      Presents q (ResidueField V)) (h : Refined176) : Degenerate := by
  obtain ⟨V,hV,c,r,hr⟩ := h
  let _ : CharP (ResidueField V) 13 := hV
  refine ⟨V,hV,c,r,?_,hr⟩
  rcases hr.2.2.2.2.2.2 with ha|hb
  · exact ha.2.2.2.1
  · exact separatedValue (bridge cert (pr V)) r (hb.1 ▸ one_ne_zero)

theorem strictMatrix (cert : Certified q)
    (pr : ∀ (V : ValuationSubring AlgClosureReal) [CharP (ResidueField V) 13],
      Presents q (ResidueField V)) (f : ℝ[X]) (a b : ℕ)
    (hp : Realizable 5 f) (hm : f.eval (-1) = -1) (hp' : f.eval 1 = 1)
    (ha : (X + 1) ^ a ∣ f + 1) (hb : (X - 1) ^ b ∣ f - 1) (hs : 165 < a*b) :
    LiftFiltered 10 17 ∨ Degenerate ∨ ProbeFiltered ∨ ContactBalanced := by
  rcases strict176 f a b hp hm hp' ha hb hs with h|h|h|h
  · exact .inl h
  · exact .inr (.inl (restrict176 cert pr h))
  · exact .inr (.inr (.inl h))
  · exact .inr (.inr (.inr h))

#print axioms obstruction
#print axioms strictMatrix
end MF01.Fibre.Matrix176
