import NLA.MF01.PureEndpoint7

/-! Divisibility tests in the chart where σ^6=7. -/
open IsLocalRing
namespace MF01.Whole7.PureChart
open Terms19 (Mon Point)

def mA : Mon := ⟨0,1,0,0,0⟩
def mB : Mon := ⟨0,0,1,0,0⟩
def mC : Mon := ⟨0,0,0,1,0⟩
def outer : Mon := ⟨1,0,0,0,1⟩

variable {R : Type*} [CommRing R] {w a b c s : R}

lemma s_columns (f : Terms)
    (ht : rem Z3 (rem mC (rem mA f))=[])
    (he : eval ⟨w,a,b,c,s⟩ f=0) :
    eval ⟨w,a,b,c,s⟩ (quo mA f)*a+
    eval ⟨w,a,b,c,s⟩ (quo mC (rem mA f))*c+
    eval ⟨w,a,b,c,s⟩ (quo Z3 (rem mC (rem mA f)))*w^3=0 := by
  rw [pivot _ mA f,pivot _ mC (rem mA f),pivot_last _ ht] at he
  simp only [val,mA,mC,Z3,pow_one,pow_zero,one_mul,mul_one] at he ⊢
  linear_combination he

variable [IsLocalRing R] [CharP (ResidueField R) 7]
local notation "π" => residue R

lemma outer_reduce (hw : π w=0) (hs : π s=0) (a b c : R) (f : Terms) :
    π (eval ⟨w,a,b,c,s⟩ f)=
      eval ⟨0,π a,π b,π c,0⟩ (headTerms outer 0 f) := by
  rw [← eval_send,show send π ⟨w,a,b,c,s⟩=⟨0,π a,π b,π c,0⟩ by simp [send,hw,hs]]
  induction f with
  | nil => rfl
  | cons t ts ih =>
    rw [headTerms,eval,ih]
    simp only [outer,cost,one_mul,zero_mul,add_zero]
    by_cases he : t.1.y+t.1.b=0
    · rw [if_pos he,eval,mod7_cast]
    · rw [if_neg he]
      by_cases hy : t.1.y=0
      · simp only [val,zero_pow (by omega : t.1.b≠0),mul_zero,zero_mul,zero_add]
      · simp only [val,zero_pow hy,zero_mul,zero_add]

def S9 := Srow F9
def S17 := Srow F17
def S18 := Srow F18
def S19 := Srow F19
def S21 := Srow F21
def S25 := Srow F25

set_option maxRecDepth 18000
set_option maxHeartbeats 2400000

lemma ac_div (hw : π w=0) (hs : π s=0) (ha : π a=0)
    (h9 : eval ⟨w,a,b,c,s⟩ S9=0) (h19 : eval ⟨w,a,b,c,s⟩ S19=0) :
    w^3∣a ∧ w^3∣c := by
  have f := s_columns S9 (by decide +kernel) h9
  have g := s_columns S19 (by decide +kernel) h19
  have h1 : headTerms outer 0 (quo mA S9)=[(⟨0,0,0,0,0⟩,4)] := by decide +kernel
  have h2 : headTerms outer 0 (quo mC (rem mA S9))=[] := by decide +kernel
  have h3 : headTerms outer 0 (quo mA S19)=[(⟨0,6,0,0,0⟩,4)] := by decide +kernel
  have h4 : headTerms outer 0 (quo mC (rem mA S19))=[(⟨0,0,0,0,0⟩,1)] := by decide +kernel
  refine solve_pair ?_ f g
  simp only [map_mul,map_sub,outer_reduce hw hs,h1,h2,h3,h4,ha]
  simpa [eval,val] using (Sat7.four_ne (K:=ResidueField R))

end MF01.Whole7.PureChart
