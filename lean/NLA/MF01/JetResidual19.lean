import NLA.MF01.JetChart19

/-! Recover scalar residual polynomials over the original valuation
    ring. A multiple of d with zero normalized residue is the error
    ideal at scale d. -/

open Polynomial IsLocalRing
namespace MF01.Hermite19.Jets
open JetRadix Bucket.Repeated

variable {V : ValuationSubring K}
local notation "π" => residue V

def layer (d x : V) (e : ResidueField V) := ∃ u, x=d*u ∧ π u=e

namespace layer
variable {d x y : V} {e k : ResidueField V}
lemma zero (d : V) : layer d 0 0 := ⟨0,by rw [mul_zero],map_zero _⟩
lemma add (h : layer d x e) (g : layer d y k) : layer d (x+y) (e+k) := by
  obtain ⟨u,rfl,rfl⟩ := h
  obtain ⟨v,rfl,rfl⟩ := g
  exact ⟨u+v,(mul_add _ _ _).symm,map_add _ _ _⟩
lemma mul (h : layer d x e) (r : V) : layer d (r*x) (π r*e) := by
  obtain ⟨u,rfl,rfl⟩ := h
  exact ⟨r*u,by ring,map_mul _ _ _⟩
lemma extend (h : layer d x 0) {t : V} (ht : t∣d) : layer t x 0 := by
  obtain ⟨u,hu,hπ⟩ := h
  obtain ⟨v,hv⟩ := ht
  exact ⟨v*u,by rw [hu,hv,mul_assoc],by rw [map_mul,hπ,mul_zero]⟩
lemma unique (hd : d≠0) (h : layer d x e) (g : layer d x k) : e=k := by
  obtain ⟨u,hu,rfl⟩ := h
  obtain ⟨v,hv,rfl⟩ := g
  rw [mul_left_cancel₀ hd (hu.symm.trans hv)]
end layer

def smaller (d : V) : Ideal V where
  carrier := {x | layer d x 0}
  zero_mem' := layer.zero d
  add_mem' := by
    intro x y hx hy
    change layer d x 0 at hx
    change layer d y 0 at hy
    change layer d (x+y) 0
    simpa only [add_zero] using hx.add hy
  smul_mem' := by
    intro r x hx
    change layer d x 0 at hx
    change layer d (r*x) 0
    simpa only [mul_zero] using hx.mul r

variable {R : Type*} [CommRing R]

def rawVal (z a b : R) (u : Mon × ℤ) := val z a b u.1*(u.2:R)

def read (z a b : R) : Terms → R
  | [] => 0
  | t::ts => rawVal z a b t+read z a b ts

def words (xs : Seq) := (List.range 21).flatMap fun i => xs.getD i []

lemma read_append (z a b : R) (x y : Terms) :
    read z a b (x++y)=read z a b x+read z a b y := by
  induction x with
  | nil => simp [read]
  | cons u x ih => simp [read,ih,add_assoc]

lemma read_entry (z a b : R) {xs : Seq} (h : onlyConstants xs=true) :
    read z a b (words xs)=entry z a b xs := by
  have hh (i : ℕ) :
      read z a b (xs.getD i [])=(JetRadix.apply z a b xs i).coeff 0 := by
    have ht : ∀ t ∈ xs.getD i [], t.1.t=0 := by
      intro t ht
      simp only [onlyConstants,List.all_eq_true,beq_iff_eq] at h
      apply h _ _ t ht
      by_cases hi : i<xs.length
      · simp only [List.getD,List.getElem?_eq_getElem hi,Option.getD_some]
        exact List.getElem_mem hi
      simp [List.getD,List.getElem?_eq_none (not_lt.mp hi)] at ht
    unfold JetRadix.apply
    generalize xs.getD i []=l at *
    induction l with
    | nil => simp [JetRadix.eval,read]
    | cons u us ih =>
      rw [read,JetRadix.eval,coeff_add,coeff_monomial,if_pos (ht _ (by simp)),
        ih (fun t ht' => ht t (by simp [ht']))]
      rfl
  rw [entry,JetRadix.sum,finsetSum_coeff,words,show (20+1:ℕ)=21 from rfl]
  generalize (21:ℕ)=m
  induction m with
  | zero => simp [read]
  | succ n ih =>
    rw [List.range_succ,List.flatMap_append,read_append,ih,List.flatMap_singleton,
      hh,Finset.sum_range_succ]

lemma reduced {T : Type*} [CommRing T] (f : R →+* T) (z a b : R) (xs : Terms) :
    f (read z a b xs)=read (f z) (f a) (f b) xs := by
  induction xs with
  | nil => simp [read]
  | cons u us ih =>
    rw [read,map_add,ih,read,rawVal,rawVal,val,val]
    simp only [map_mul,map_pow,map_intCast]

def c1 := words data.r17
def c2 := words data.r21
def c3 := words data.r25

set_option maxRecDepth 12000 in
lemma all_constant : onlyConstants data.r17=true ∧ onlyConstants data.r21=true ∧
    onlyConstants data.r25=true := by decide +kernel

namespace ResidualChart
variable (g : ResidualChart V)

lemma raw (d : V) (hd : ∀ i j k : ℕ, 20 < i+j+9*k →
    layer d (g.z^i*g.a^j*g.b^k) 0) :
    layer d (read g.z g.a g.b c1) 0 ∧ layer d (read g.z g.a g.b c2) 0 ∧
    layer d (read g.z g.a g.b c3) 0 := by
  let I := smaller d
  let f := Ideal.Quotient.mk I
  have hI : ∀ x ∈ I, π x=0 := by
    intro x hx
    obtain ⟨u,hu,hπ⟩ := (show layer d x 0 from hx)
    rw [hu,map_mul,hπ,mul_zero]
  have hN : Negligible (f g.z) (f g.a) (f g.b) 20 := by
    intro i j k hi
    rw [← map_pow,← map_pow,← map_pow,← map_mul,← map_mul]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (hd i j k hi)
  obtain ⟨hu,hv,hw⟩ := g.constraints I hI hN
  have he (xs : Seq) (h : onlyConstants xs=true)
      (hh : entry (f g.z) (f g.a) (f g.b) xs=0) :
      layer d (read g.z g.a g.b (words xs)) 0 := by
    change read g.z g.a g.b (words xs) ∈ I
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    rw [reduced,read_entry _ _ _ h]
    exact hh
  exact ⟨he _ all_constant.1 hu,he _ all_constant.2.1 hv,he _ all_constant.2.2 hw⟩

end ResidualChart
end MF01.Hermite19.Jets
