import NLA.MF01.TwinsLiftedWindow

/-! Read the complete fifth row at one endpoint, down to an error of
zero residue after division by t. The sixth row is kept modulo t. -/
open Polynomial IsLocalRing
namespace MF01.LastGate.ContactLift.Ends.Twins
open Zoom
variable {V : ValuationSubring AlgClosureReal}
local notation "π" => residue V
variable {S B I Z A D P Q U W K M N : V[X]} {t x y h : V} {k : ℕ}


structure LiftedPair (t y : V) (P U I : V[X]) (a : ResidueField V) : Prop where
  five : AtOrder t ((P^2).coeff 5-y-U.coeff 3*I.coeff 2) a
  six : t∣(P^2).coeff 6-I.coeff 2

lemma Window.read_pair (a : Window k t S B I Z A D) (hk : 6<k) (ht : π t=0)
    (hx : I.coeff 0=t^2*x) (hy : I.coeff 1=t*y) (hy' : π y=0) (hi : I.map π=0)
    (ha : A^2=P^2+C t*N) (hu : D=U+C t*M)
    (hd : U.natDegree≤4) (hh : U.coeff 4=1) :
    LiftedPair t y P U I (π (M.coeff 5)*π x-π (N.coeff 5)) := by
  obtain ⟨F,hF,hc⟩ := a.lifted ht hx hy hy' hi ha hu
  obtain ⟨h5,h6⟩ := main_rows x y (I.coeff 2) hd hh
  constructor
  · have he := hc 5 (by decide) (by omega)
    rw [h5,show (5:ℕ)-4=1 by decide,pow_one] at he
    refine ⟨F.coeff 5-N.coeff 5+t*Z.coeff 5,by linear_combination he,?_⟩
    rw [map_add,map_sub,map_mul,ht,zero_mul,add_zero,← coeff_map,hF,coeff_mul_C,coeff_map]
  have he := hc 6 (by decide) hk
  rw [h6] at he
  exact ⟨_,by rw [he,add_sub_cancel_left]⟩

lemma opposite_zero {n : ℕ} (hp : Fits t n (taylor 1 P) U) (hn : Even n) :
    t∣P.coeff 0-1 := by
  let M := Ideal.span ({t} : Set V)
  let φ := Ideal.Quotient.mk M
  have ht : φ t=0 := Ideal.Quotient.eq_zero_iff_mem.mpr
    (Ideal.mem_span_singleton.mpr (dvd_refl _))
  have he : φ (P.coeff 0-1)=0 := by
    rw [map_sub,map_one,← coeff_map,unshift_mod φ ht hp,coeff_zero_eq_eval_zero,
      eval_pow,eval_sub,eval_X,eval_one,zero_sub,hn.neg_pow,one_pow,sub_self]
  exact Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp he)

lemma opposite_one {n : ℕ} (hp : Fits t n P U) :
    t∣(taylor 1 P).coeff 0-1 := by
  let M := Ideal.span ({t} : Set V)
  let φ := Ideal.Quotient.mk M
  have ht : φ t=0 := Ideal.Quotient.eq_zero_iff_mem.mpr
    (Ideal.mem_span_singleton.mpr (dvd_refl _))
  have he : φ ((taylor 1 P).coeff 0-1)=0 := by
    rw [map_sub,map_one,← coeff_map,map_taylor,map_one,fit_mod φ ht hp,taylor_pow,taylor_X,
      coeff_zero_eq_eval_zero,eval_pow,eval_add,eval_X,eval_C,zero_add,one_pow,sub_self]
  exact Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp he)

end MF01.LastGate.ContactLift.Ends.Twins
