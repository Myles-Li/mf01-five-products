import NLA.MF01.TripleRead
import NLA.MF01.TripleIdentities

/-! The weighted identities apply over an arbitrary residue field,
not only at points with coordinates in the prime field. -/
open Polynomial
namespace MF01.LastGate.ContactLift.Ends.Triple.Cert
open Digits13.Weighted Ix
variable {F : Type*} [Field F] [CharP F 13] {P Q W : F[X]} {d : F} {m : ℕ}

omit [CharP F 13] in
lemma live (h : Model P Q W d) (hd : d≠0)
    (h4 : (P^2).coeff 4=0) (h5 : (P^2).coeff 5=0) : False := by
  rw [evaluate h 4 (by decide)] at h4
  rw [evaluate h 5 (by decide)] at h5
  have hn : W≠0 := ne_zero_of_natDegree_gt ((by decide : 0<4).trans_le h.minW)
  have he : W.coeff W.natDegree≠0 := by rw [coeff_natDegree];exact leadingCoeff_ne_zero.mpr hn
  have hi := h.minW
  have hj := h.maxW
  apply he
  rcases (show W.natDegree=4 ∨ W.natDegree=5 by omega) with hu|hu
  · rw [hu];exact (mul_eq_zero.mp h4).resolve_left hd
  rw [hu];exact (mul_eq_zero.mp h5).resolve_left hd

def Rules (m : ℕ) (b : Bool) (Q : F[X]) := ∀ i, Expr.ev (point Q) (rel m b i)=0

lemma rules (h : Model P Q W d) (hv : Prior m Q) :
    (Rules m false Q ∧ (P^2).coeff 4=Q.coeff 4*(P^2).coeff 5) ∨ Rules m true Q := by
  have hz (b : Bool) (i : ℕ) (hi : i≤3) : Expr.ev (point Q) (rel m b i)=0 := by
    interval_cases i <;> simp only [rel,readG h hv] <;> apply vanish h <;> decide
  rcases h.either with he|he
  · have hh : (P^2).coeff 4=Q.coeff 4*(P^2).coeff 5 := by
      rw [evaluate h 4 (by decide),evaluate h 5 (by decide),he];ring
    left
    refine ⟨?_,hh⟩
    intro i
    by_cases hi : i≤3
    · exact hz false i hi
    by_cases hi' : i=4
    · rw [hi',rel,if_neg (by decide),Expr.ev_sub,Expr.ev_mul,readQ h hv,readG h hv,readG h hv,
        hh,sub_self]
    obtain ⟨j,rfl⟩ : ∃ j, i=j+5 := ⟨i-5,by omega⟩
    cases j <;> simp [rel]
  right
  intro i
  by_cases hi : i≤3
  · exact hz true i hi
  by_cases hi' : 5 < i
  · obtain ⟨j,rfl⟩ : ∃ j, i=j+6 := ⟨i-6,by omega⟩
    exact Expr.ev_zero _
  rcases (show i=4 ∨ i=5 by omega) with rfl|rfl <;>
    rw [rel,if_pos rfl,Expr.ev_sub,readConv (readQ h hv),readP h hv,← coeff_sub] <;>
    exact coeff_eq_zero_of_natDegree_lt (he.trans_lt (by decide))

lemma advance {a : Ix} {u v w : ℕ} (h : Model P Q W d) (hd : d≠0)
    (hv : Prior m Q) (ha : (profile a).1=m)
    (h0 : Proves m false 5 a u) (h5 : Proves m true 5 a v) (h4 : Proves m true 4 a w) :
    Prior (m+1) Q := by
  have vanish_target {i k : ℕ} {b : Bool} (hh : Proves m b i a k) (hr : Rules m b Q)
      (hn : point Q a≠0) : (P^2).coeff i=0 := by
    rw [← readG h hv]
    exact (mul_eq_zero.mp (hh.zero (point Q) hr)).resolve_right (pow_ne_zero k hn)
  have hx : point Q a=0 := by
    by_contra hn
    rcases rules h hv with ⟨hr,he⟩|hr
    · have hh := vanish_target h0 hr hn
      exact live h hd (by rw [he,hh,mul_zero]) hh
    exact live h hd (vanish_target h4 hr hn) (vanish_target h5 hr hn)
  intro i hi
  by_cases hi' : (profile i).1<m
  · exact hv i hi'
  have hinj : Function.Injective (fun j : Ix => (profile j).1) := by
    intro x y
    cases x <;> cases y <;> simp [profile]
  have he : i=a := hinj (show (profile i).1=(profile a).1 by omega)
  rw [he];exact hx

theorem prior_five (h : Model P Q W d) (hd : d≠0) : Prior 5 Q := by
  have h1 : Prior 1 Q := by intro i;cases i <;> simp [profile]
  have h2 := advance h hd h1 rfl proof105 proof115 proof114
  have h3 := advance h hd h2 rfl proof205 proof215 proof214
  have h4 := advance h hd h3 rfl proof305 proof315 proof314
  exact advance h hd h4 rfl proof405 proof415 proof414

end MF01.LastGate.ContactLift.Ends.Triple.Cert
