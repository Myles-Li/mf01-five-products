import NLA.MF01.LastNormalize
import NLA.MF01.DepressedExtra

/-! Weights of the three finite coefficient lists used by the resultant.
    The first argument is the normalized list and the second is the original. -/
open Polynomial
namespace MF01.LastGate.Depressed.Extra
variable {F : Type*} [Field F] {P U : F[X]} {w l : F} {m n : ℕ}

def Weighs (w : F) (n : ℕ) (f g : ℕ → F) := ∀ i, i≤n → f i*w^(n-i)=g i

lemma weighted_mul {x x' y y' : F} {k : ℕ}
    (hx : x*w^m=x') (hy : y*w^n=y') (hk : k=m+n) :
    x*y*w^k=x'*y' := by
  rw [hk,pow_add,mul_mul_mul_comm,hx,hy]

lemma Weighs.conv {f f' g g' : ℕ → F} (hf : Weighs w m f f') (hg : Weighs w n g g')
    (k : ℕ) (hm : k≤m) (hn : k≤n) :
    convAt f g k*w^(m+n-k)=convAt f' g' k := by
  rw [convAt,convAt,Finset.sum_mul]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.mem_range] at hi
  exact weighted_mul (hf i (by omega)) (hg (k-i) (by omega)) (by omega)

lemma b_weight (hc : Coupled P U w 1) : Weighs w 8 (bAt P) (bAt U) := by
  intro i hi
  rw [bAt,bAt,if_pos hi,if_pos hi,hc.one]

lemma s_weight (hc : Coupled P U w 1) (hw : w≠0) :
    Weighs w 16 (sAt P (l/w^13)) (sAt U l) := by
  intro i hi
  rw [sAt,sAt,if_pos hi,if_pos hi,sub_mul,hc.one]
  by_cases hk : i≤3
  · rw [if_pos hk,if_pos hk,weighted_mul (div_mul_cancel₀ l (pow_ne_zero 13 hw))
      (hc.one 7 (3-i)) (by omega : 16-i=13+(3-i))]
  rw [if_neg hk,if_neg hk,zero_mul]

lemma l_weight (hc : Coupled P U w 1) (hw : w≠0) :
    Weighs w 24 (lAt P (l/w^13)) (lAt U l) := by
  have hs := s_weight (l:=l) hc hw
  intro i _
  rw [lAt,lAt]
  by_cases hi : 1 ≤ i ∧ i≤4
  · rw [if_pos hi,if_pos hi,Finset.sum_mul]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.mem_range] at hj
    exact weighted_mul (hs.conv hs (12-j) (by omega) (by omega)) (hc.one 3 (4-i-j))
      (by omega)
  rw [if_neg hi,if_neg hi,zero_mul]

end MF01.LastGate.Depressed.Extra
