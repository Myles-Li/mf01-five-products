import NLA.MF01.ContactLiftDivide

/-! A coprime cubic factor forces the subleading coefficient of P.
The gap constraint must be divided before reducing. -/
open Polynomial IsLocalRing
namespace MF01.LastGate.ContactLift
variable {R K : Type*} [CommRing R] [Field K] {V : ValuationSubring K}
local notation "π" => residue V

lemma leading_pair {f g : R[X]} {m n : ℕ} (hf : f.natDegree≤m+1)
    (hg : g.natDegree≤n+1) :
    (f*g).coeff (m+1+(n+1))=f.coeff (m+1)*g.coeff (n+1) ∧
    (f*g).coeff (m+n+1)=f.coeff (m+1)*g.coeff n+f.coeff m*g.coeff (n+1) := by
  have h0 (p q : R[X]) : (p*q).coeff 0=p.coeff 0*q.coeff 0 := by
    simp only [coeff_zero_eq_eval_zero,eval_mul]
  have h1 (p q : R[X]) : (p*q).coeff 1=p.coeff 0*q.coeff 1+p.coeff 1*q.coeff 0 := by
    rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => p.coeff i*q.coeff j)]
    simp [Finset.sum_range_succ]
  have e := reflect_mul _ _ hf hg
  have a := congrArg (fun p : R[X] => p.coeff 0) e
  have b := congrArg (fun p : R[X] => p.coeff 1) e
  simp only [h0,h1,coeff_reflect,revAt_le (Nat.zero_le _),revAt_le (Nat.succ_pos _),
    Nat.sub_zero] at a b
  rw [revAt_le (show 1≤m+1+(n+1) by omega),show m+1+(n+1)-1=m+n+1 by omega] at b
  exact ⟨a,b⟩

lemma skew {P S B L E : R[X]} (h : Six P S B L E) :
    8*(S^2-P).coeff 11=3*P.coeff 31*(S^2-P).coeff 12 := by
  have hj := coeff_eq_zero_of_natDegree_lt (h.degJ.trans_lt (by decide : 6<15))
  have hg := coeff_eq_zero_of_natDegree_lt (h.degG.trans_lt (by decide : 12<31))
  rw [coeff_sub,sq,(leading_pair h.degB h.degB).2,h.topB] at hj
  rw [coeff_sub,sq,(leading_pair h.degS h.degS).2,h.topS] at hg
  rw [h.quotient,coeff_add,coeff_add,(leading_pair h.degB h.degL).1,
    (leading_pair h.degB h.degL).2,h.topB,
    coeff_eq_zero_of_natDegree_lt (h.degE.trans_lt (by decide : 8<11)),
    coeff_eq_zero_of_natDegree_lt (h.degE.trans_lt (by decide : 8<12))]
  linear_combination 4*h.skewL+6*L.coeff 4*hj+3*L.coeff 4*hg

theorem trace [CharP (ResidueField V) 13] (c : IntegralUnit V 12 14)
    {D : (ResidueField V)[X]} (hs : c.S.map π=T (ResidueField V)*D)
    (hc : IsCoprime (T (ResidueField V)) D) :
    (c.P.map π).coeff 31= -8 := by
  obtain ⟨d,u,A,hd,-,hg,hu,he⟩ := first c hs hc
  have h := skew c.prog.toSix
  rw [hg,coeff_C_mul,coeff_C_mul,mul_left_comm,mul_left_comm (3*c.P.coeff 31)] at h
  have hr := congrArg π (mul_left_cancel₀ hd h)
  simp only [map_mul,map_ofNat,← coeff_map,he,coeff_neg,coeff_C_mul,headJ.1,headJ.2] at hr
  have hn : (21:ResidueField V)≠0 := by
    exact_mod_cast (show ((21:ℕ):ResidueField V)≠0 from fun hh =>
      (by decide : ¬13∣21) ((CharP.cast_eq_zero_iff _ 13 _).mp hh))
  apply mul_left_cancel₀ (mul_ne_zero hn hu)
  linear_combination hr

end MF01.LastGate.ContactLift
