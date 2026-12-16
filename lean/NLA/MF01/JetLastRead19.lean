import NLA.MF01.JetLastB19
import NLA.MF01.JetTriSquareSupport19

open IsLocalRing Polynomial
namespace MF01.Hermite19.Jets.Cubic.Last
open JetRadix

variable {R T : Type*} [CommRing R] [CommRing T]

lemma read_entry (z a b : R) {xs : Seq} (h : onlyConstants xs=true) :
    read z a b (words xs)=(sum z a b 19 xs).coeff 0 := by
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
  rw [JetRadix.sum,finsetSum_coeff,words,show (19+1:ℕ)=20 from rfl]
  generalize (20:ℕ)=m
  induction m with
  | zero => simp [read]
  | succ n ih =>
    rw [List.range_succ,List.flatMap_append,read_append,ih,List.flatMap_singleton,
      hh,Finset.sum_range_succ]

lemma read_total (z a b v : R) {xs : Tri Seq} (h : Tri.constant3 xs) :
    read3 z a b v (terms xs)=(Tri.total z a b v 19 xs).coeff 0 := by
  simp only [read3,terms,Tri.total,Tri.lift,Tri.value,coeff_add,← map_pow,coeff_C_mul,
    read_entry _ _ _ h.1,read_entry _ _ _ h.2.1,read_entry _ _ _ h.2.2]

lemma map_read (f : R →+* T) (z a b v : R) (xs : Tri Terms) :
    f (read3 z a b v xs)=read3 (f z) (f a) (f b) (f v) xs := by
  simp only [read3,map_add,map_mul,map_pow,reduced]

end MF01.Hermite19.Jets.Cubic.Last
