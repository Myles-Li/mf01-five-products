import NLA.MF01.CrossLiftConjugate

/-! The difference of the two exact solutions is divided by one
    nonzero element of V/(13). Cancellation only takes place in the
    residue field, not in the nonreduced quotient. -/
open Polynomial IsLocalRing
namespace MF01.LastGate.CrossLift

variable {R F : Type*} [CommRing R] [Field F]

structure Chain (ρ : R →+* F) : Prop where
  unit : ∀ x, ρ x≠0 → IsUnit x
  total : ∀ x y : R, x∣y ∨ y∣x

theorem thick_chain (V : ValuationSubring AlgClosureReal) [CharP (ResidueField V) 13] :
    Chain (Thick.bar V) := by
  refine ⟨fun x => (Thick.unit _ x).mpr,?_⟩
  have hr : Function.Surjective (Thick.red V) := Ideal.Quotient.mk_surjective
  intro x y
  obtain ⟨a,rfl⟩ := hr x
  obtain ⟨b,rfl⟩ := hr y
  exact ((PreValuationRing.iff_dvd_total.mp (inferInstance : PreValuationRing V)).total a b).imp
    (map_dvd (Thick.red V)) (map_dvd (Thick.red V))

variable {ρ : R →+* F} {σ : R →+* R}

lemma Chain.least (h : Chain ρ) (l : List R) {a : R} (ha : a∈l) :
    ∃ d ∈ l, ∀ x ∈ l, d∣x := by
  induction l generalizing a with
  | nil => simp at ha
  | cons x l ih =>
    by_cases hl : ∃ t, t∈l
    · obtain ⟨t,ht⟩ := hl
      obtain ⟨d,hd,hx⟩ := ih ht
      rcases h.total x d with hh|hh
      · refine ⟨x,List.mem_cons_self,?_⟩
        intro y hy
        rcases List.mem_cons.mp hy with rfl|hy'
        · exact dvd_refl _
        exact hh.trans (hx y hy')
      refine ⟨d,List.mem_cons_of_mem _ hd,?_⟩
      intro y hy
      rcases List.mem_cons.mp hy with rfl|hy'
      · exact hh
      exact hx y hy'
    refine ⟨x,List.mem_cons_self,?_⟩
    intro y hy
    rcases List.mem_cons.mp hy with rfl|hy'
    · exact dvd_refl _
    exact (hl ⟨_,hy'⟩).elim

structure Diff (ρ : R →+* F) (σ : R →+* R) where
  δ : R
  chain : Chain ρ
  nz : δ≠0
  small : ρ δ=0

namespace Diff
variable (d : Diff ρ σ)
def has (x : R) (y : F) : Prop := ∃ w, x-σ x=d.δ*w ∧ ρ w=y
def poly (P : R[X]) (Q : F[X]) : Prop := ∀ i, d.has (P.coeff i) (Q.coeff i)

variable {d} {x t : R} {y u : F}

lemma has.unique (h : d.has x y) (k : d.has x u) : y=u := by
  obtain ⟨a,ha,rfl⟩ := h
  obtain ⟨b,hb,rfl⟩ := k
  by_contra hn
  have hu := d.chain.unit (a-b) (by rw [map_sub];exact sub_ne_zero.mpr hn)
  exact d.nz (hu.mul_left_eq_zero.mp (by rw [mul_sub,← ha,← hb,sub_self]))

lemma has.fixed (h : d.has x y) : ρ (σ x)=ρ x := by
  obtain ⟨a,ha,-⟩ := h
  have he := congrArg ρ ha
  rw [map_sub,map_mul,d.small,zero_mul,sub_eq_zero] at he
  exact he.symm

lemma has.add (h : d.has x y) (k : d.has t u) : d.has (x+t) (y+u) := by
  obtain ⟨a,ha,rfl⟩ := h
  obtain ⟨b,hb,rfl⟩ := k
  refine ⟨a+b,?_,map_add ρ _ _⟩
  rw [map_add,mul_add,← ha,← hb]
  ring

lemma has.sub (h : d.has x y) (k : d.has t u) : d.has (x-t) (y-u) := by
  obtain ⟨a,ha,rfl⟩ := h
  obtain ⟨b,hb,rfl⟩ := k
  refine ⟨a-b,?_,map_sub ρ _ _⟩
  rw [map_sub,mul_sub,← ha,← hb]
  ring

lemma has.mul (h : d.has x y) (k : d.has t u) : d.has (x*t) (y*ρ t+ρ x*u) := by
  have ht := k.fixed
  obtain ⟨a,ha,rfl⟩ := h
  obtain ⟨b,hb,rfl⟩ := k
  refine ⟨a*σ t+x*b,?_,by rw [map_add,map_mul,map_mul,ht]⟩
  rw [map_mul,mul_add,← mul_assoc,← ha,mul_left_comm d.δ x,← hb]
  ring

lemma const (d : Diff ρ σ) {x : R} (h : σ x=x) : d.has x 0 :=
  ⟨0,by rw [h,sub_self,mul_zero],map_zero ρ⟩

lemma nat (d : Diff ρ σ) (n : ℕ) : d.has (n:R) 0 := d.const (map_natCast σ n)

lemma has.zero {x : R} (h : d.has x y) (hz : x=0) : y=0 :=
  h.unique (d.const (by rw [hz,map_zero]))

lemma has.pow (h : d.has x y) (n : ℕ) : d.has (x^n) (n*ρ x^(n-1)*y) := by
  induction n with
  | zero => simpa using d.const (map_one σ)
  | succ n ih =>
    rw [pow_succ]
    have he := ih.mul h
    rw [map_pow] at he
    convert he using 1
    cases n with
    | zero => simp
    | succ n =>
      rw [Nat.succ_sub_one,Nat.succ_sub_one,pow_succ]
      push_cast
      ring

end Diff
end MF01.LastGate.CrossLift
