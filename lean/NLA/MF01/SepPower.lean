import NLA.MF01.SepData
import NLA.MF01.Binomial19

open Polynomial MF01.Hermite19

namespace MF01.Terms19.Packed.Sep

open Expr

variable {F : Type*} [Field F] (x : Point F) (D : F)

/-- Coordinates centred at the first endpoint, so D is the 19th power
    of the separation. Point slots denote x,y,r,s,b, in that order. -/
noncomputable def quartic : F[X] :=
  X^4 + C x.y*X^3 + C x.z*X^2 + C x.w*X + C x.a

noncomputable def sep : F[X] := X^9*(X^19-C D)*quartic x + C x.b*X^19

lemma sep_first : sep x D = base x + C (-D)*X^13 -
    C D * (C x.y*X^12 + C x.z*X^11 + C x.w*X^10 + C x.a*X^9) := by
  dsimp [sep,base,quartic]
  rw [map_neg]
  ring

lemma sep_degree : (sep x D).natDegree ≤ 32 := by
  dsimp [sep,quartic]
  compute_degree!

lemma sep_bound : (sep x D - base x).natDegree ≤ 13 := by
  rw [sep_first,show ∀ a b c : F[X], a+b-c-a = b-c by intros;ring]
  compute_degree!

lemma sep_19 : ((sep x D)^10).coeff 301 = ((base x)^10).coeff 301 - 10*D := by
  have hs : (base x + C (-D)*X^13).natDegree ≤ 32 := by
    dsimp [base]
    compute_degree!
  have he : (sep x D - (base x + C (-D)*X^13)).natDegree ≤ 12 := by
    rw [sep_first,sub_right_comm,sub_self,zero_sub,natDegree_neg]
    compute_degree!
  have hh := coeff_eq_zero_of_natDegree_lt
    ((power_error (sep_degree x D) hs he 9).trans_lt (by decide : 32*9+12 < 301))
  rw [coeff_sub,sub_eq_zero] at hh
  have hu := linear_power (base_degree x) (by decide : 13 ≤ 32)
    (by decide : 32*8+2*13 < 301) (by decide) (-D)
  have htop : ((base x)^9).coeff (9*32) = 1 := by
    rw [coeff_pow_of_natDegree_le (base_degree x)]
    norm_num [base,coeff_X_pow,coeff_C_mul_X_pow]
  rw [hh,hu,show (301:ℕ)-13=9*32 by decide,htop]
  norm_num
  ring

variable [CharP F 19]

lemma p5_eval (i : ℕ) (hi : i ≤ 9) :
    read x (d.p5.getD i []) = ((sep x D)^5).coeff (160-i) := by
  have h := (d.sound x powers).1 i (by omega)
  have hh := coeff_eq_zero_of_natDegree_lt
    ((power_error (sep_degree x D) (base_degree x) (sep_bound x D) 4).trans_lt
       (by omega : 32*4+13 < 160-i))
  rw [coeff_sub,sub_eq_zero] at hh
  rw [h,front_coeff (base_degree x) _ _ (by omega),hh]

lemma p10_eval (i : ℕ) (hi : i ≤ 18) :
    read x (d.p10.getD i []) = ((sep x D)^10).coeff (320-i) := by
  have h := (d.sound x powers).2 i (by omega)
  have hh := coeff_eq_zero_of_natDegree_lt
    ((power_error (sep_degree x D) (base_degree x) (sep_bound x D) 9).trans_lt
      (by omega : 32*9+13 < 320-i))
  rw [coeff_sub,sub_eq_zero] at hh
  rw [h,front_coeff (base_degree x) _ _ (by omega),hh]

lemma front_rows (h : rootFree (sep x D)) :
    read x CertB.f9 = 0 ∧ read x CertB.f17 = 0 ∧ read x CertB.f18 = 0 := by
  rw [← front.1,← front.2.1,← front.2.2.1,p5_eval x D _ (by decide),
    p10_eval x D _ (by decide),p10_eval x D _ (by decide)]
  exact ⟨h.1,h.2.1,h.2.2.1⟩

lemma delta_eq (h : rootFree (sep x D)) : read x delta = D := by
  have h19 := h.2.2.2.1
  have h1 : rootCoeff (sep x D) 15 = 10*x.y := by
    have he := p10_eval x D 1 (by decide)
    rw [front.2.2.2] at he
    exact he.symm.trans (by norm_num [read,mon];ring)
  rw [h1,sep_19,mul_pow] at h19
  have hp : (10:F)^19 = 10 := by
    have hn : (19:F) = 0 := by exact_mod_cast CharP.cast_eq_zero F 19
    calc
      _ = 10 + 19*(526315789473684210:F) := by norm_num
      _ = _ := by rw [hn,zero_mul,add_zero]
  rw [hp] at h19
  have he := (d.sound x powers).2 19 (by decide)
  rw [front_coeff (base_degree x) _ _ (by decide)] at he
  have hc := eval_eqn x delta_check
  rw [signed_read,eval_mul,eval_one,eval_append,signed_read,he] at hc
  have hm : eval x [(⟨19,0,0,0,0⟩,-10)] = -(10*x.y^19) := by
    norm_num [eval,atom,mon]
    ring
  rw [hc,hm,Int.cast_ofNat,show 32*10-19=(301:ℕ) by decide]
  have hn : (19:F) = 0 := by exact_mod_cast CharP.cast_eq_zero F 19
  calc
    _ = 2*(((base x)^10).coeff 301 - 10*D - 10*x.y^19) + 19*D + D := by ring
    _ = D := by rw [h19,sub_self,hn];ring

end MF01.Terms19.Packed.Sep
