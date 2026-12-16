import NLA.MF01.TwinsPureLiftR

/-! The four high and four low rows of the same monic division. -/
open Polynomial IsLocalRing
namespace MF01.LastGate.ContactLift.Ends.Twins
open Zoom

variable {R : Type*} [CommRing R] {U : R[X]}

noncomputable def shortQuot (P U : R[X]) := short P/ₘU

lemma short_high (P : R[X]) (hu : U.Monic) (hd : U.natDegree=4) :
    let T := shortQuot P U
    T.coeff 3=(P^2).coeff 7 ∧
    T.coeff 2=(P^2).coeff 6-U.coeff 3*T.coeff 3 ∧
    T.coeff 1=(P^2).coeff 5-U.coeff 3*T.coeff 2-U.coeff 2*T.coeff 3 ∧
    T.coeff 0=(P^2).coeff 4-U.coeff 3*T.coeff 1-U.coeff 2*T.coeff 2-U.coeff 1*T.coeff 3 := by
  let T := shortQuot P U
  have hT : T.natDegree≤3 := by
    have hs : (short P).natDegree≤7 := pack_deg _
    rw [show T=short P/ₘU from rfl,natDegree_divByMonic _ hu,hd];omega
  have hm : U.coeff 4=1 := hd ▸ hu.coeff_natDegree
  have hr := natDegree_modByMonic_lt (short P) hu (by intro h;rw [h,natDegree_one] at hd;omega)
  have row (i : ℕ) (hi : 4 ≤ i) (hi' : i<8) : (U*T).coeff i=(P^2).coeff i := by
    have he := congrArg (fun F : R[X] => F.coeff i) (modByMonic_add_div (short P) U)
    rw [coeff_add,coeff_eq_zero_of_natDegree_lt (by omega : (short P%ₘU).natDegree < i),
      zero_add] at he
    exact he.trans (by rw [short,coeff_pack,if_pos hi'])
  have e7 := row 7 (by decide) (by decide)
  have e6 := row 6 (by decide) (by decide)
  have e5 := row 5 (by decide) (by decide)
  have e4 := row 4 (by decide) (by decide)
  have ht (i : ℕ) (hi : 3 < i) := coeff_eq_zero_of_natDegree_lt (hT.trans_lt hi)
  have hz (i : ℕ) (hi : 4 < i) := coeff_eq_zero_of_natDegree_lt (hd.trans_lt hi)
  simp only [conv_n] at e4 e5 e6 e7
  norm_num [Finset.sum_range_succ,hm,ht 4 (by decide),ht 5 (by decide),ht 6 (by decide),
    ht 7 (by decide),hz 5 (by decide),hz 6 (by decide),hz 7 (by decide)] at e4 e5 e6 e7
  exact ⟨e7,by linear_combination e6,by linear_combination e5,by linear_combination e4⟩

lemma short_low (P U : R[X]) :
    let T := shortQuot P U
    let M := short P%ₘU
    M.coeff 0=(P^2).coeff 0-U.coeff 0*T.coeff 0 ∧
    M.coeff 1=(P^2).coeff 1-(U.coeff 0*T.coeff 1+U.coeff 1*T.coeff 0) ∧
    M.coeff 2=(P^2).coeff 2-(U.coeff 0*T.coeff 2+U.coeff 1*T.coeff 1+U.coeff 2*T.coeff 0) ∧
    M.coeff 3=(P^2).coeff 3-(U.coeff 0*T.coeff 3+U.coeff 1*T.coeff 2+
      U.coeff 2*T.coeff 1+U.coeff 3*T.coeff 0) := by
  simp only [shortQuot,modByMonic_eq_sub_mul_div,coeff_sub,conv_n (q:=short P/ₘU),
    Finset.sum_range_succ,Finset.sum_range_zero,Nat.reduceSub,zero_add]
  simp only [short,coeff_pack,if_pos (by decide : 0<8),if_pos (by decide : 1<8),
    if_pos (by decide : 2<8),if_pos (by decide : 3<8),and_self]

end MF01.LastGate.ContactLift.Ends.Twins
