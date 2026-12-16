import NLA.MF01.TwinsLowerFive

/-! Read the last two coefficients of the lower link at an arbitrary
common divisor of t and the lower normalization. -/
open Polynomial IsLocalRing
namespace MF01.LastGate.ContactLift.Ends.Twins
open Zoom
variable {V : ValuationSubring AlgClosureReal}
local notation "π" => residue V


variable {J T M : V[X]} {t δ : V} {x y : ResidueField V}

lemma Compare.lower_at (h : Compare t 8 3 8 J T) (hn : δ≠0) (ht : δ∣t)
    (he : T=C δ*M) (hd : M.natDegree<4)
    (h2 : AtOrder δ (t*J.coeff 2) x) (h3 : AtOrder δ (J.coeff 3) y) :
    M.map π=C x*X^2+C y*X^3 := by
  have eq (i : ℕ) (hi : i≤3) : δ*M.coeff i=J.coeff i*t^(3-i) := by
    rw [← h.early i hi,he,coeff_C_mul]
  have hx : π (M.coeff 2)=x := by
    apply AtOrder.unique (μ:=δ) (x:=t*J.coeff 2) _ h2 hn
    exact ⟨M.coeff 2,by rw [eq 2 (by decide),show 3-2=(1:ℕ) by decide,pow_one,mul_comm],rfl⟩
  have hy : π (M.coeff 3)=y := by
    apply AtOrder.unique (μ:=δ) (x:=J.coeff 3) _ h3 hn
    exact ⟨M.coeff 3,by rw [eq 3 le_rfl,Nat.sub_self,pow_zero,mul_one],rfl⟩
  ext i
  rw [coeff_map,coeff_add,coeff_C_mul_X_pow,coeff_C_mul_X_pow]
  by_cases hi : i≤1
  · rw [if_neg (by omega),if_neg (by omega),add_zero]
    obtain ⟨v,hv⟩ := ht
    have hh : M.coeff i=J.coeff i*t^(2-i)*v := by
      apply mul_left_cancel₀ hn
      rw [eq i (by omega),show 3-i=2-i+1 by omega,pow_succ,hv];ring
    rw [hh,map_mul,map_mul,map_pow,h.small,zero_pow (by omega : 2-i≠0),mul_zero,zero_mul]
  by_cases hu : 4 ≤ i
  · rw [if_neg (by omega),if_neg (by omega),add_zero,
      coeff_eq_zero_of_natDegree_lt (hd.trans_le hu),map_zero]
  interval_cases i <;> norm_num [hx,hy]

end MF01.LastGate.ContactLift.Ends.Twins
