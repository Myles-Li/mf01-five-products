import Joined
import Terminal

/-! Entry point for the remaining matrix check. The reduction to the six
scalar equations is conditional on actual row-span data, not on generic rank. -/
namespace MF01.Fibre
open LastGate Polynomial Uni
variable {F : Type*} [Field F] [CharP F 13]

lemma regular {T : F} (hn : ¬Exceptional T) : Regular T := by
  apply denominators
  intro t ht
  simp [allowed] at ht
  simp only [Exceptional,not_or] at hn
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp only [Nat.cast_zero,Nat.cast_ofNat] <;> tauto

theorem incompatible {T : F} {p : Pt F} {S B L E : F[X]}
    (hz : p.z≠0) (hg : p.g≠0) (h : FullRows (output T p) S B L E) :
    ¬ Recovered T p := by
  intro hc
  have hr := regular (seven T p S B L E hz hg h)
  obtain ⟨u,v,hn,hl⟩ := General.last h
  exact terminal hr hc hg (General.equations h.toSix) hn hl

/-- Pointwise row-span step. The actual 2098 by 2342 arrays are checked
separately in C++. There is no rank hypothesis and no division by a minor. -/
def dot {n : ℕ} (r y : Fin n → F) := ∑ i, r i * y i
def SpanRow {n k : ℕ} (M : Fin k → Fin n → F) (w : Fin n → F) :=
  ∃ v : Fin k → F, ∀ j, w j = ∑ i, v i * M i j

omit [CharP F 13] in
lemma killRow {n k : ℕ} {M : Fin k → Fin n → F} {w y : Fin n → F}
    (h : SpanRow M w) (hy : ∀ i, dot (M i) y=0) : dot w y=0 := by
  obtain ⟨v,hv⟩ := h
  unfold dot at *
  simp only [hv,Finset.sum_mul,mul_assoc]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum,hy,mul_zero,Finset.sum_const_zero]

omit [CharP F 13] in
lemma killPair {n k : ℕ} {M : Fin k → Fin n → F} {r t y : Fin n → F}
    {h c w f : F} (hy : ∀ i, dot (M i) y=0) (hw : w≠0)
    (hr : dot r y=w) (ht : dot t y=w*f)
    (hx : SpanRow M (fun j => h*t j-c*r j)) : h*f=c := by
  have he := killRow hx hy
  unfold dot at he hr ht
  simp only [sub_mul,mul_assoc,Finset.sum_sub_distrib,← Finset.mul_sum,hr,ht] at he
  apply mul_right_cancel₀ hw
  linear_combination he

def solvedRow {n k : ℕ} (M : Fin k → Fin n → F) (r y : Fin n → F) (w h c f : F) :=
  ∃ t : Fin n → F, dot t y=w*f ∧ SpanRow M (fun j => h*t j-c*r j)

structure RowWitness (T : F) (p : Pt F) where
  M : Fin 2098 → Fin 2342 → F
  y : Fin 2342 → F
  r : Fin 2342 → F
  eval : dot r y=p.g*p.z^16
  null : ∀ i, dot (M i) y=0
  base : SpanRow M (fun j => val (T-1) baseRow * r j)
  z : solvedRow M r y (p.g*p.z^16) (horner (T-1) H0) (val (T-1) right0) p.z
  c : solvedRow M r y (p.g*p.z^16) (horner (T-1) H1) (val (T-1) right1) p.c
  d : solvedRow M r y (p.g*p.z^16) (horner (T-1) H2) (val (T-1) right2) p.d
  e : solvedRow M r y (p.g*p.z^16) (horner (T-1) H3) (val (T-1) right3) p.e
  g : solvedRow M r y (p.g*p.z^16) (horner (T-1) H4) (val (T-1) right4) p.g

omit [CharP F 13] in
theorem RowWitness.recover {T : F} {p : Pt F} (w : RowWitness T p)
    (hz : p.z≠0) (hg : p.g≠0) : Recovered T p := by
  have hw := mul_ne_zero hg (pow_ne_zero 16 hz)
  have one : ∀ {a b f}, solvedRow w.M w.r w.y (p.g*p.z^16) a b f → a*f=b := by
    rintro a b f ⟨t,ht,hx⟩
    exact killPair w.null hw w.eval ht hx
  refine ⟨?_,one w.z,one w.c,one w.d,one w.e,one w.g⟩
  have he := killRow w.base w.null
  have hr := w.eval
  unfold dot at he hr
  simp only [mul_assoc,← Finset.mul_sum,hr] at he
  exact (mul_eq_zero.mp he).resolve_right hw

theorem noRows {T : F} {p : Pt F} {S B L E : F[X]} (hz : p.z≠0) (hg : p.g≠0)
    (h : FullRows (output T p) S B L E) : ¬ Nonempty (RowWitness T p) :=
  fun ⟨w⟩ => incompatible hz hg h (w.recover hz hg)

/-- This states the missing bridge explicitly. It suffices to produce
the six scalar identities at one normalized point. -/
def RecoveryBridge (F : Type*) [Field F] : Prop :=
  ∀ (T : F) (p : Pt F) (S B L E : F[X]), p.z≠0 → p.g≠0 →
  FullRows (output T p) S B L E → Regular T → Recovered T p

theorem separatedValue (bridge : RecoveryBridge F) (r : Core F 11 16)
    (hd : r.d≠0) : r.θ=0 := by
  by_contra ht
  rcases refineCore r with h|h|⟨a,b,c,d,e,he,ha,-,reg⟩
  · exact hd h
  · exact ht h
  have h := r.prog
  rw [he] at h
  have hp := sub_ne_zero.mpr ha
  obtain ⟨S,B,L,E,hf⟩ := normalize hp h
  have hz := inv_ne_zero hp
  have hg := mul_ne_zero (pow_ne_zero 6 hz) (neg_ne_zero.mpr ht)
  exact incompatible hz hg hf (bridge _ _ _ _ _ _ hz hg hf reg)
#print axioms incompatible
#print axioms noRows
#print axioms separatedValue
end MF01.Fibre
