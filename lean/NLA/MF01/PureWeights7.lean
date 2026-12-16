import NLA.MF01.PureTable7

/-! Initial forms over an arbitrary valuation ring. The weights are
chosen before normalization. Only the residue map is used here. -/
open IsLocalRing
namespace MF01.Whole7.PureChart
open Terms19 (Point Mon)

def cost (w m : Mon) := w.y*m.y+w.z*m.z+w.w*m.w+w.a*m.a+w.b*m.b
def support (w : Mon) (d : ℕ) (f : Terms) :=
  f.all fun t => decide (d ≤ cost w t.1)

def headTerms (w : Mon) (d : ℕ) : Terms → Terms
  | [] => []
  | t::ts =>
    let q := headTerms w d ts
    if cost w t.1=d then (t.1,t.2%7)::q else q

variable {R : Type*} [CommRing R]
def mulW (w : Mon) (k : R) (x : Point R) : Point R :=
  ⟨k^w.y*x.y,k^w.z*x.z,k^w.w*x.w,k^w.a*x.a,k^w.b*x.b⟩

lemma mulW_val (w : Mon) (k : R) (x : Point R) (m : Mon) :
    val (mulW w k x) m = k^(cost w m)*val x m := by
  simp only [mulW,val,cost,mul_pow,pow_add,pow_mul]
  ring

def scaled (w : Mon) (d : ℕ) (k : R) (x : Point R) : Terms → R
  | [] => 0
  | t::ts => k^(cost w t.1-d)*val x t.1*t.2+scaled w d k x ts

lemma factor_out (w : Mon) (d : ℕ) (k : R) (x : Point R) {f : Terms}
    (h : support w d f=true) : eval (mulW w k x) f = k^d*scaled w d k x f := by
  induction f with
  | nil => simp [eval,scaled]
  | cons t ts ih =>
    simp only [support,List.all_cons,Bool.and_eq_true,decide_eq_true_eq] at h
    rw [eval,mulW_val,ih h.2,scaled,mul_add,← mul_assoc,← mul_assoc,← pow_add,
      Nat.add_sub_of_le h.1]

lemma scaled_zero [NoZeroDivisors R] (w : Mon) (d : ℕ) {k : R} (x : Point R)
    {f : Terms} (h : support w d f=true) (hn : k≠0) (he : eval (mulW w k x) f=0) :
    scaled w d k x f=0 := by
  rw [factor_out w d k x h] at he
  exact (mul_eq_zero.mp he).resolve_left (pow_ne_zero _ hn)

variable [IsLocalRing R] [CharP (ResidueField R) 7]
local notation "π" => residue R

lemma mod7_cast {F : Type*} [Field F] [CharP F 7] (v : ℤ) :
    ((v%7:ℤ):F)=(v:F) := by
  have hm := congrArg (Int.castRingHom F) (Int.emod_add_mul_ediv v 7)
  have h7 : (7:F)=0 := by exact_mod_cast CharP.cast_eq_zero F 7
  simpa only [Int.coe_castRingHom,Int.cast_add,Int.cast_mul,Int.cast_ofNat,h7,zero_mul,add_zero] using hm

lemma reduce_scaled (w : Mon) (d : ℕ) {k : R} (x : Point R)
    {f : Terms} (h : support w d f=true) (hk : π k=0) :
    π (scaled w d k x f) = eval (send π x) (headTerms w d f) := by
  induction f with
  | nil => simp [scaled,eval,headTerms]
  | cons t ts ih =>
    simp only [support,List.all_cons,Bool.and_eq_true,decide_eq_true_eq] at h
    rw [scaled,map_add,ih h.2,map_mul,map_mul,map_pow,hk,headTerms]
    by_cases he : cost w t.1=d
    · simp only [he,if_true,eval,mod7_cast,val,send,map_pow,map_mul,map_intCast,
        Nat.sub_self,pow_zero,one_mul]
    · simp only [if_neg he,zero_pow (by omega : cost w t.1-d≠0),zero_mul,zero_add]

lemma head_zero [NoZeroDivisors R] (w : Mon) (d : ℕ) {k : R} (x : Point R)
    {f : Terms} (h : support w d f=true) (hk : π k=0) (hn : k≠0)
    (he : eval (mulW w k x) f=0) : eval (send π x) (headTerms w d f)=0 := by
  rw [← reduce_scaled w d x h hk,scaled_zero w d x h hn he,map_zero]

end MF01.Whole7.PureChart
