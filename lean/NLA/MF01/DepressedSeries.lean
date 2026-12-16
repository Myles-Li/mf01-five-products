import NLA.MF01.DepressedEntry

/-! The square of U^7 agrees with U through degree 25 when U starts
    with 1,0. For the non-even branch put t = c²/b³. -/
open Polynomial
namespace MF01.LastGate.Depressed.Series
variable {F : Type*} [Field F] {T Y A G : F[X]} {b c d e f t lam : F}

lemma recurrence (hy : Y.coeff 0=1) (n : ℕ) :
    (Y^2).coeff (n+1)=2*Y.coeff (n+1)+
      ∑ i ∈ Finset.range n, Y.coeff (i+1)*Y.coeff (n-i) := by
  rw [sq,coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => Y.coeff i*Y.coeff j),Finset.sum_range_succ,Finset.sum_range_succ',
    hy,Nat.sub_self,Nat.sub_zero,hy]
  simp only [Nat.add_sub_add_right,one_mul,mul_one]
  ring

structure Initial (Y : F[X]) (b c t : F) : Prop where
  balance : c^2=b^3*t
  start : Y.coeff 0=1
  next : Y.coeff 1=0
  s2 : (Y^2).coeff 2=b
  s3 : (Y^2).coeff 3=c
  s4 : (Y^2).coeff 4=b^2*(-4-t)
  s5 : (Y^2).coeff 5=4*b*c
  s6 : (Y^2).coeff 6=b^3*(1+2*t)
  rest : ∀ i : ℕ, 6 < i → i < 20 → (Y^2).coeff i=0

variable [CharP F 13]

lemma square_terms (h : Data T Y A G 0 lam) :
    (T^7).coeff 0=1 ∧ (T^7).coeff 1=0 ∧ ∀ i : ℕ, i<26 → ((T^7)^2).coeff i=T.coeff i := by
  have hs : (T^7).coeff 0=1 := by
    have hu := h.u
    rw [coeff_zero_eq_eval_zero] at hu ⊢
    rw [eval_pow,hu,one_pow]
  obtain ⟨R,hr⟩ := frob_start h.u
  rw [h.next,zero_pow (by decide),map_zero,zero_mul,add_zero] at hr
  have hd : X^26∣(T^7)^2-T := by
    refine ⟨R*T,?_⟩
    rw [← pow_mul,show 7*2=13+1 by decide,pow_succ,hr]
    ring
  refine ⟨hs,?_,fun i hi => coeff_dvd_sub hd hi⟩
  have he := coeff_dvd_sub hd (by decide : 1<26)
  rw [sq,next_product,hs,h.next] at he
  apply mul_left_cancel₀ (two_unit13 (F:=F))
  linear_combination he

lemma solve_d (hb : b≠0) (ht : c^2=b^3*t) (he : 3*b*d+3*c^2-b^3=0) :
    d=b^2*(-4-t) := by
  have hn : (3:F)≠0 := by
    exact_mod_cast (show ((3:ℕ):F)≠0 from fun hz =>
      (by decide : ¬13∣3) ((CharP.cast_eq_zero_iff F 13 _).mp hz))
  apply mul_left_cancel₀ (mul_ne_zero hn hb)
  linear_combination he-3*ht+b^3*(zero13 (F:=F))

lemma solve_f (ht : c^2=b^3*t) (hd : d=b^2*(-4-t)) (hf : f= -4*b*d-2*c^2-2*b^3) :
    f=b^3*(1+2*t) := by
  linear_combination hf-4*b*hd-2*ht+b^3*(zero13 (F:=F))

lemma initial (h : Data T Y A G 0 lam) (hb : T.coeff 2≠0)
    (ht : (T.coeff 3)^2=(T.coeff 2)^3*t)
    (he : T.coeff 5=4*T.coeff 2*T.coeff 3)
    (hf : T.coeff 6= -4*T.coeff 2*T.coeff 4-2*(T.coeff 3)^2-2*(T.coeff 2)^3)
    (hd : 3*T.coeff 2*T.coeff 4+3*(T.coeff 3)^2-(T.coeff 2)^3=0) :
    Initial (T^7) (T.coeff 2) (T.coeff 3) t := by
  obtain ⟨h0,h1,hs⟩ := square_terms h
  have hh := solve_d hb ht hd
  exact ⟨ht,h0,h1,hs 2 (by decide),hs 3 (by decide),(hs 4 (by decide)).trans hh,
    (hs 5 (by decide)).trans he,(hs 6 (by decide)).trans (solve_f ht hh hf),
    fun i hi hu => (hs i (by omega)).trans (coeff_eq_zero_of_natDegree_lt (h.deg.trans_lt hi))⟩

end MF01.LastGate.Depressed.Series
