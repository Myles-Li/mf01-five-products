import NLA.MF01.JetEvenSquareChart19

open Polynomial IsLocalRing
namespace MF01.Hermite19.Jets.Even
open JetRadix Bucket.EvenSquare

variable {V : ValuationSubring K}
local notation "π" => residue V

variable {R : Type*} [CommRing R]
def words (xs : Seq) := (List.range 28).flatMap fun i => xs.getD i []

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
  rw [entry,JetRadix.sum,finsetSum_coeff,words,show (27+1:ℕ)=28 from rfl]
  generalize (28:ℕ)=m
  induction m with
  | zero => simp [read]
  | succ n ih =>
    rw [List.range_succ,List.flatMap_append,read_append,ih,List.flatMap_singleton,
      hh,Finset.sum_range_succ]

def c1 := words data.r17
def c2 := words data.r21
def c3 := words data.r25

set_option maxRecDepth 24000 in
lemma all_constant : onlyConstants data.r17=true ∧ onlyConstants data.r21=true ∧
    onlyConstants data.r25=true := by decide +kernel

namespace Case
variable (g : Case V)

lemma raw (d : V) (hd : ∀ i j k : ℕ, 27 < i+j+9*k →
    layer d (g.z^i*g.a^j*g.b^k) 0) :
    layer d (read g.z g.a g.b c1) 0 ∧ layer d (read g.z g.a g.b c2) 0 ∧
    layer d (read g.z g.a g.b c3) 0 := by
  let I := smaller d
  let f := Ideal.Quotient.mk I
  have hI : ∀ x ∈ I, π x=0 := by
    intro x hx
    obtain ⟨u,hu,hπ⟩ := (show layer d x 0 from hx)
    rw [hu,map_mul,hπ,mul_zero]
  have hN : Negligible (f g.z) (f g.a) (f g.b) 27 := by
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

lemma axis {w z a b : V} (hw : π w=0)
    (hz : g.z=w*z) (ha : g.a=w*a) (hb : g.b=w^9*b) :
    layer (w^27) (read (w*z) (w*a) (w^9*b) c1) 0 ∧
    layer (w^27) (read (w*z) (w*a) (w^9*b) c2) 0 ∧
    layer (w^27) (read (w*z) (w*a) (w^9*b) c3) 0 := by
  rw [← hz,← ha,← hb]
  apply g.raw
  intro i j k hi
  rw [hz,ha,hb]
  exact layer.power hw hi _ (axis_raw w z a b i j k) (dvd_refl _)

end Case
end MF01.Hermite19.Jets.Even
