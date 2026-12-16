import NLA.MF01.CollisionCert
import NLA.MF01.Binomial19
import NLA.MF01.CollisionSound

/-! A complete necessary dichotomy at a collision for quartics with
    zero cubic coefficient. This uses no assumption on the residue field size. -/

namespace MF01.Terms19

variable {K : Type*} [Field K] (x : Point K)

def eraseZA (f : Form) := f.filter fun t => t.1.z == 0 && t.1.a == 0

lemma erase_eq (hz : x.z = 0) (ha : x.a = 0) (f : Form) :
    eval x (eraseZA f) = eval x f := by
  induction f with
  | nil => rfl
  | cons t ts ih =>
    rw [eraseZA,List.filter_cons]
    split
    · rw [eval_cons,eval_cons,← ih]
      rfl
    · rename_i h
      have h0 : atom x t = 0 := by
        by_cases he : t.1.z = 0
        · have hn : t.1.a ≠ 0 := by simpa [he] using h
          simp [atom,mon,ha,zero_pow hn]
        · simp [atom,mon,hz,zero_pow he]
      rw [eval_cons,h0,zero_add]
      exact ih

open CollisionCert MF01.Hermite19

variable [CharP K 19]

theorem classify (h : rootFree (pol x)) :
    x.z = 0 ∧ x.a = 0 ∧ (x.b = 0 ∨ x.y = 0 ∧ x.w = 0) := by
  have hz' := data.witness_sound x front quot tail h check0
  have ha' := data.witness_sound x front quot tail h check1
  simp only [mon,pow_zero,one_mul,mul_one] at hz' ha'
  have hz : x.z = 0 := by by_contra hn; exact pow_ne_zero _ hn hz'
  have ha : x.a = 0 := by by_contra hn; exact pow_ne_zero _ hn ha'
  refine ⟨hz,ha,?_⟩
  by_cases hb : x.b = 0
  · exact .inl hb
  right
  obtain ⟨_,h17,_,h19⟩ := data.first_four x front h
  rw [← erase_eq x hz ha,show eraseZA (data.p10.getD 17 []) =
      [(⟨2,0,0,0,1⟩,18),(⟨0,0,1,0,1⟩,14)] by decide +kernel] at h17
  rw [← erase_eq x hz ha,show eraseZA (data.p10.getD 19 []) =
      [(⟨3,0,0,0,1⟩,4),(⟨1,0,1,0,1⟩,17)] by decide +kernel] at h19
  norm_num [eval,atom,mon] at h17 h19
  have h250 : (250:K) ≠ 0 := by exact_mod_cast (cast19_ne (F:=K) 250 (by decide))
  have h14 : (14:K) ≠ 0 := by exact_mod_cast (cast19_ne (F:=K) 14 (by decide))
  have hy : x.y = 0 := by
    have hy' : 250 * x.y^3 * x.b = 0 := by
      calc
        _ = 17*x.y*(x.y^2*x.b*18+x.w*x.b*14) - 14*(x.y^3*x.b*4+x.y*x.w*x.b*17) := by ring
        _ = 0 := by rw [h17,h19];ring
    by_contra hn
    exact mul_ne_zero (mul_ne_zero h250 (pow_ne_zero _ hn)) hb hy'
  refine ⟨hy,?_⟩
  rw [hy,zero_pow (by decide),zero_mul,zero_mul,zero_add] at h17
  exact (mul_eq_zero.mp ((mul_eq_zero.mp h17).resolve_right h14)).resolve_right hb

def evenFactor (y w : K) :=
  y*(y^2+15*w)*(y^2+11*w)*(y^4+10*y^2*w+17*w^2)

theorem classify_even (h : rootFree (pol x)) : evenFactor x.y x.w = 0 := by
  obtain ⟨hz,ha,_⟩ := classify x h
  obtain ⟨_,_,h18,_⟩ := data.first_four x front h
  rw [← erase_eq x hz ha,show eraseZA (data.p10.getD 18 []) =
      [(⟨9,0,0,0,0⟩,10),(⟨7,0,1,0,0⟩,18),(⟨5,0,2,0,0⟩,12),(⟨3,0,3,0,0⟩,1),
       (⟨1,0,4,0,0⟩,6)] by decide +kernel] at h18
  norm_num [eval,atom,mon] at h18
  have h10 : (10:K) ≠ 0 := by exact_mod_cast (cast19_ne (F:=K) 10 (by decide))
  have h19 : (19:K) = 0 := by exact_mod_cast CharP.cast_eq_zero K 19
  apply (mul_eq_zero.mp (show 10 * evenFactor x.y x.w = 0 from ?_)).resolve_left h10
  dsimp [evenFactor]
  calc
    _ = (x.y^9*10 + (x.y^7*x.w*18 + (x.y^5*x.w^2*12 +
         (x.y^3*x.w^3 + x.y*x.w^4*6)))) +
         19*(18*x.y^7*x.w + 232*x.y^5*x.w^2 + 1101*x.y^3*x.w^3 + 1476*x.y*x.w^4) := by ring
    _ = 0 := by rw [h18,h19]; ring

end MF01.Terms19

open Polynomial

namespace MF01.Hermite19

variable {F : Type*} [Field F] [CharP F 19]

theorem zero_cubic_collision {m : F[X]} (hm : m.Monic) (hd : m.natDegree = 4)
    (hc : m.coeff 3 = 0) (a b : F)
    (h : rootFree ((X+C 0)^9*(X^19-C ((0:F)^19))*m +
      (C (b*9)*X^19 + C (a*12)*X^27))) :
    a = 0 ∧ m.coeff 1 = 0 ∧ (b = 0 ∨ m = X^4) ∧
      Terms19.evenFactor (m.coeff 2) (m.coeff 0) = 0 := by
  have h4 : m.coeff 4 = 1 := by rw [← hd,coeff_natDegree,hm.leadingCoeff]
  have hq : m = X^4+C (m.coeff 2)*X^2+C (m.coeff 1)*X+C (m.coeff 0) := by
    ext i
    rw [coeff_add,coeff_add,coeff_add,coeff_X_pow,coeff_C_mul_X_pow,coeff_C_mul_X,coeff_C]
    by_cases hi : i ≤ 4
    · have : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 := by omega
      rcases this with rfl|rfl|rfl|rfl|rfl <;> norm_num [h4,hc]
    · rw [coeff_eq_zero_of_natDegree_lt (by omega),if_neg (by omega),if_neg (by omega),
        if_neg (by omega),if_neg (by omega)]
      ring
  let x : Terms19.Point F := ⟨m.coeff 2,m.coeff 1,m.coeff 0,a*12,b*9⟩
  have hx : rootFree (Terms19.pol x) := by
    rw [map_zero,add_zero,zero_pow (by decide),map_zero,sub_zero,hq] at h
    convert h using 1
    dsimp [Terms19.pol,x]
    ring
  obtain ⟨hz,ha,hb⟩ := Terms19.classify x hx
  have h9 : (9:F) ≠ 0 := by exact_mod_cast (cast19_ne (F:=F) 9 (by decide))
  have h12 : (12:F) ≠ 0 := by exact_mod_cast (cast19_ne (F:=F) 12 (by decide))
  refine ⟨(mul_eq_zero.mp ha).resolve_right h12,hz,?_,Terms19.classify_even x hx⟩
  rcases hb with he|⟨hy,hw⟩
  · exact .inl ((mul_eq_zero.mp he).resolve_right h9)
  · right
    change m.coeff 2 = 0 at hy
    change m.coeff 1 = 0 at hz
    change m.coeff 0 = 0 at hw
    simpa [hy,hz,hw] using hq

end MF01.Hermite19
