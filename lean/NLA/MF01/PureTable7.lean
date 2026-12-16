import NLA.MF01.Stretch7

/-! Rewrite each integer coefficient as a power of 7 times an integer.
The fourth free coefficient has been normalized to 1, so that slot now
holds 7. Use a different unit multiplier on each row. -/
namespace MF01.Whole7.PureChart
open Terms19 (Point Mon)

def strip : ℕ → ℤ → ℕ × ℤ
  | 0,v => (0,v)
  | i+1,v =>
    if v%7=0 then
      let t := strip i (v/7)
      (t.1+1,t.2)
    else (0,v)

lemma strip_val (i : ℕ) (v : ℤ) : 7^(strip i v).1*(strip i v).2=v := by
  induction i generalizing v with
  | zero => simp [strip]
  | succ i ih =>
    simp only [strip]
    split
    · rename_i h
      rw [pow_succ',mul_assoc,ih]
      simpa only [h,zero_add] using Int.emod_add_mul_ediv v 7
    · simp

def convertTerm (u : ℤ) (t : Mon × ℤ) : Mon × ℤ :=
  let (j,v) := strip 8 (t.2*u)
  (⟨t.1.y,t.1.z,t.1.w,t.1.a,j⟩,v)

def clean (u : ℤ) (v : Vec) (i : ℕ) := (layer v i).flat.map (convertTerm u)

def F9 := clean 6 raw.j 9
def F17 := clean 5 raw.g 17
def F18 := clean 1 raw.g 18
def F19 := clean 3 raw.g 19
def F21 := clean 3 raw.e 21
def F25 := clean 3 raw.e 25

variable {R : Type*} [CommRing R]

lemma clean_val (z a b c : R) (u : ℤ) (f : Terms) :
    eval ⟨z,a,b,c,7⟩ (f.map (convertTerm u)) = eval ⟨z,a,b,c,1⟩ f * (u:R) := by
  induction f with
  | nil => simp [eval]
  | cons t ts ih =>
    have h := congrArg (Int.castRingHom R) (strip_val 8 (t.2*u))
    simp only [Int.coe_castRingHom,Int.cast_mul,Int.cast_pow,Int.cast_ofNat] at h
    rw [List.map_cons,eval,eval,ih,add_mul]
    simp only [convertTerm,val,one_pow,mul_one]
    rw [mul_assoc _ ((7:R)^_),h,← mul_assoc _ (t.2:R)]

lemma clean_zero {z a b c : R} (u : ℤ) {v : Vec} {i : ℕ}
    (h : value ⟨z,a,b,c,1⟩ v i=0) :
    eval ⟨z,a,b,c,7⟩ (clean u v i)=0 := by
  rw [clean,clean_val,Expr.at_flat,show (layer v i).atPoint ⟨z,a,b,c,1⟩=0 from h,zero_mul]

def All (H : Terms → Prop) := H F9 ∧ H F17 ∧ H F18 ∧ H F19 ∧ H F21 ∧ H F25

theorem cleaned {z a b c : R} (h : Zeros ⟨z,a,b,c,1⟩) :
    All (fun f => eval ⟨z,a,b,c,7⟩ f=0) := by
  obtain ⟨q,r,s,t,u,v⟩ := h
  exact ⟨clean_zero 6 q,clean_zero 5 r,clean_zero 1 s,clean_zero 3 t,
    clean_zero 3 u,clean_zero 3 v⟩

end MF01.Whole7.PureChart
