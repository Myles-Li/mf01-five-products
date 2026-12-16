import NLA.MF01.TwinsRootClose

/-! The third lower row on the right is known modulo t. Its
integer representative is 55 a^5. The second coefficient of the
quartic is needed only in the residue field. -/
open Polynomial IsLocalRing
namespace MF01.LastGate.ContactLift.Ends.Twins
open Zoom
variable {V : ValuationSubring AlgClosureReal}
local notation "π" => residue V


variable {P W U N : V[X]} {t a β u v y d η : V} {x : ResidueField V}

lemma baseW_rows (a : V) :
    let K := baseW a^2-X*(X+C a)^7
    K.coeff 3=55*a^5 ∧ K.coeff 4=65*a^4 ∧ K.coeff 5=91*a^3 ∧
    K.coeff 6=91*a^2 ∧ K.coeff 7=13*a ∧ K.coeff 8=0 := by
  simp only [sq,coeff_sub,conv_n (baseW a) (baseW a),coeff_X_mul,coeff_X_add_C_pow]
  norm_num [Finset.sum_range_succ,baseW,coeff_pack,Nat.choose]
  repeat' constructor
  all_goals ring

lemma baseW_high (a : V) (i : ℕ) (hi : 4 ≤ i) :
    (13:V)∣(baseW a^2-X*(X+C a)^7).coeff i := by
  by_cases hb : 8 < i
  · have h : (baseW a^2-X*(X+C a)^7).natDegree≤8 := by
      apply (natDegree_sub_le _ _).trans
      exact max_le (by rw [natDegree_pow];have := (baseW_bound a).1;omega) (by compute_degree)
    rw [coeff_eq_zero_of_natDegree_lt (h.trans_lt hb)];exact dvd_zero _
  obtain ⟨_,h4,h5,h6,h7,h8⟩ := baseW_rows a
  interval_cases i <;> simp only [h4,h5,h6,h7,h8,show (65:V)=13*5 by norm_num,
    show (91:V)=13*7 by norm_num,mul_assoc]
  all_goals first | exact dvd_mul_right _ _ | exact dvd_zero _

variable [CharP (ResidueField V) 13]

lemma Signal.lower (s : Signal t P x a (t*β) U N u v y d η)
    (hp : P.natDegree≤8) (ht : P.coeff 8=1) (hw : W.natDegree≤4) (hw' : W.coeff 4=1)
    (hs : (W^2-P).natDegree≤3) :
    C t∣W-baseW a ∧ t∣(W^2-P).coeff 3-55*a^5 := by
  let K := X*(X+C a)^7
  have hn : t∣13 := ⟨t*η,by rw [s.thirteen,pow_two,mul_assoc]⟩
  have hh : C t∣P-K := by
    have hu : C t∣C (t^2) := by rw [map_pow];exact dvd_pow_self _ (by decide)
    have he : C t∣rightRoot a (t*β)-K := by
      refine ⟨C (7*β)*(X+C a)^6,?_⟩
      unfold rightRoot K;simp only [map_mul];ring
    convert dvd_add (hu.trans (s.octic_close hp ht)) he using 1;ring
  have he : C t∣W-baseW a := by
    obtain ⟨h1,h2⟩ := baseW_bound a
    apply high_dvd (A:=W+baseW a) ((natDegree_add_le _ _).trans (max_le hw h1))
    · rw [coeff_add,hw',h2,one_add_one_eq_two];exact unit_two V (by decide : 2<13)
    intro i
    left
    rw [show (W+baseW a)*(W-baseW a)=(W^2-P)+(P-K)-(baseW a^2-K) by ring,
      coeff_sub,coeff_add,coeff_eq_zero_of_natDegree_lt (hs.trans_lt (by omega : 3<4+i)),
      zero_add]
    rw [C_dvd_iff_dvd_coeff] at hh
    exact dvd_sub (hh _) (hn.trans (baseW_high _ _ (by omega)))
  have hu : C t∣W^2-P-(baseW a^2-K) := by
    convert dvd_sub (dvd_mul_of_dvd_left he (W+baseW a)) hh using 1;ring
  rw [C_dvd_iff_dvd_coeff] at hu
  refine ⟨he,?_⟩
  have h3 := hu 3
  rw [coeff_sub] at h3
  unfold K at h3
  rwa [(baseW_rows a).1] at h3

end MF01.LastGate.ContactLift.Ends.Twins
