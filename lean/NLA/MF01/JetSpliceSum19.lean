import NLA.MF01.JetSplice19

open Polynomial
namespace MF01.JetRadix

def rebase (d : ℤ) (x : Terms) : Terms := x.map fun t => (t.1,t.2*d)

def matches0 (D E : ℤ) (x y : Seq) :=
  rebase E (x.getD 0 [])=rebase D (y.getD 0 [])

variable {R : Type*} [CommRing R]
variable {d e : ℕ} {x y : Seq} {z a q b t : R}

lemma rebase_value (D : ℤ) (xs : Terms) :
    eval (0:R) 0 0 (rebase D xs)=eval 0 0 0 xs*C (D:R) := by
  induction xs with
  | nil => simp [rebase,JetRadix.eval]
  | cons t xs ih =>
    rw [show rebase D (t::xs)=(t.1,t.2*D)::rebase D xs from rfl,
      JetRadix.eval,JetRadix.eval,add_mul,ih]
    rw [Int.cast_mul,← mul_assoc,← C_mul_X_pow_eq_monomial,← C_mul_X_pow_eq_monomial,
      map_mul,mul_right_comm _ (C _)]

lemma same_origin {D E : ℤ} {u v : R} {s r : Bool}
    (hu : u*(D:R)=1) (hv : v*(E:R)=1)
    (hx : valid s d x) (hy : valid r e y) (h : matches0 D E x y) :
    sum 0 0 0 d x*C u=sum 0 0 0 e y*C v := by
  rw [origin hx,origin hy,apply,apply]
  have he := congrArg (eval (0:R) 0 0) h
  rw [rebase_value,rebase_value] at he
  calc
    _ = eval (0:R) 0 0 (x.getD 0 [])*C (E:R)*(C u*C v) := by
      rw [mul_comm (C u),← mul_assoc, mul_assoc _ (C (E:R)) _,← map_mul,mul_comm (E:R),hv,
        map_one,mul_one]
    _ = _ := by
      rw [he,← mul_assoc,mul_assoc _ (C (D:R)) _,← map_mul,mul_comm (D:R),hu,map_one,mul_one]

lemma ann_sum (hx : valid true d x) (hz : t*z*19=0) (ha : t*a=0) :
    C t*(sum z a 0 d x-sum 0 0 0 d x)=0 := by
  rw [origin hx,JetRadix.sum,mul_sub,Finset.mul_sum,
    Finset.sum_eq_single_of_mem 0 (show 0 ∈ Finset.range (d+1) by simp)]
  · have hs := valid_get hx (show 0≤d by omega)
    have eq : apply z a 0 x 0=apply 0 0 0 x 0 := by
      unfold apply
      generalize x.getD 0 []=f at *
      induction f with
      | nil => rfl
      | cons u us ih =>
        have hu := (hs u (by simp)).1
        unfold weight at hu
        rw [JetRadix.eval,JetRadix.eval,ih (fun t ht => hs t (by simp [ht]))]
        simp only [val,show u.1.z=0 by omega,show u.1.a=0 by omega,pow_zero]
    rw [eq,sub_self]
  intro i hi hn
  have hs := valid_get hx (Nat.le_of_lt_succ (Finset.mem_range.mp hi))
  unfold apply
  generalize x.getD i []=f at *
  induction f with
  | nil => simp [JetRadix.eval]
  | cons u us ih =>
    have hu := hs u (by simp)
    rw [JetRadix.eval,mul_add,ih (fun t ht => hs t (by simp [ht])),add_zero,
      ← C_mul_X_pow_eq_monomial,← mul_assoc,← map_mul]
    suffices t*(val z a 0 u.1*(u.2:R))=0 by rw [this,map_zero,zero_mul]
    unfold val
    by_cases hb : u.1.b=0
    · rw [hb,pow_zero,mul_one]
      by_cases hu' : u.1.a=0
      · obtain ⟨w,hw⟩ := hu.2 rfl hn hu' hb
        have he := hu.1
        unfold weight at he
        have hi : 0<u.1.z := by omega
        rw [hu',pow_zero,mul_one,hw,Int.cast_mul,Int.cast_ofNat,
          show z^u.1.z=z*z^(u.1.z-1) by rw [← pow_succ',Nat.sub_add_cancel hi]]
        linear_combination z^(u.1.z-1)*(w:R)*hz
      rw [show a^u.1.a=a*a^(u.1.a-1) by rw [← pow_succ',Nat.sub_add_cancel (by omega)]]
      linear_combination z^u.1.z*a^(u.1.a-1)*(u.2:R)*ha
    rw [zero_pow hb,mul_zero,zero_mul,mul_zero]

lemma div_sum (hq : t∣q) (hb : t∣b) (e : ℕ) (y : Seq) :
    C t∣sum q b 0 e y-sum 0 0 0 e y := by
  let I := Ideal.span ({t}:Set R)
  let f := Ideal.Quotient.mk I
  have hq' : f q=0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr hq)
  have hb' : f b=0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr hb)
  rw [C_dvd_iff_dvd_coeff]
  intro i
  apply Ideal.mem_span_singleton.mp
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  change f _=0
  rw [← coeff_map,Polynomial.map_sub,sum_map,sum_map,hq',hb',map_zero,sub_self,coeff_zero]

lemma splice_sum {D E : ℤ} {u v : R}
    (hu : u*(D:R)=1) (hv : v*(E:R)=1)
    (hx : valid true d x) (hy : valid false e y) (h : matches0 D E x y)
    (hz : t*z*19=0) (ha : t*a=0) (hq : t∣q) (hb : t∣b) :
    Splice (C t) (sum z a 0 d x*C u) (sum q b 0 e y*C v) (sum 0 0 0 d x*C u) := by
  constructor
  · rw [← sub_mul,← mul_assoc,ann_sum hx hz ha,zero_mul]
  rw [same_origin hu hv hx hy h,← sub_mul]
  exact dvd_mul_of_dvd_left (div_sum hq hb e y) _

end MF01.JetRadix
