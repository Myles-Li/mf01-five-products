import NLA.MF01.JetEvenZ19

/-! One leading expression for every common divisor of the four
    competing scales. No ordering of the four is assumed. -/
open IsLocalRing
namespace MF01.Hermite19.Jets.Even
open JetRadix

variable {V : ValuationSubring K} [CharP (ResidueField V) 19]
local notation "π" => residue V

def vectorB {F : Type*} [Field F] (x y A B H G : F) (n i : ℕ) :=
  if i<10 then A*y^(n-10-i)*x^i
  else if i<20 then B*y^(12-i)*x^(i-10)
  else if i=20 then H else G

lemma termB {w x y b l d A B H G : V} (hw : π w=0) (hl : π l=0)
    (hp : 19=x*y^8*l*3985034625) (hb : w^9=b*l)
    {n : ℕ} (hn : 15 ≤ n) (hn' : n≤17)
    (ha : b*w^(n-9)*x=d*A) (hc : b^2*w^3*x=d*B)
    (hh : b^3=d*H) (hg : (w*y)^19=d*G)
    {t : Term} (h : allowed n t) :
    layer d (rawVal (w*y) (w*x) b t)
      (amount (vectorB (π x) (π y) (π A) (π B) (π H) (π G) n) (ruleB n t)) := by
  obtain ⟨⟨k,i,v,r⟩,m⟩ := t
  obtain ⟨hle,hhi,hd,hf,he⟩ := h
  simp only [JetRadix.weight] at hle hhi hd hf he
  rw [termB_eq]
  let tmp : Option Tag :=
    if i+9*v+r=n ∧ v=1 ∧ 0 < i then some (i-1,m%19)
    else if i+9*v+r=21 ∧ v=2 ∧ 0 < i then some (i+9,m%19)
    else if v=3 then some (20,m%19)
    else if i+9*v+r=19 ∧ i=0 ∧ v=0 then some (21,m%19)
    else none
  change layer d (w^(r+i)*y^r*x^i*b^v*(m:V)) (amount (vectorB (π x) (π y) (π A) (π B) (π H) (π G) n) tmp)
  unfold tmp
  have hv : v=0 ∨ v=1 ∨ v=2 ∨ v=3 := by omega
  rcases hv with rfl|rfl|rfl|rfl
  · rw [if_neg (by omega),if_neg (by omega),if_neg (by omega),pow_zero,mul_one]
    by_cases hi : i=0
    · subst i
      rw [pow_zero,mul_one,Nat.add_zero]
      by_cases hr : 19 ≤ r
      · refine ⟨G*(w*y)^(r-19)*(m:V),?_,?_⟩
        · rw [← mul_pow,show (w*y)^r=(w*y)^19*(w*y)^(r-19) by
            rw [← pow_add,Nat.add_sub_of_le hr],hg]
          ring
        by_cases he : r=19
        · simp [he,amount,vectorB,intmod]
        simp [he,amount,hw,zero_pow (by omega : r-19≠0)]
      have hm := hd rfl (by omega) (.inr rfl)
      rw [if_neg (by omega),amount]
      refine ⟨A*w^(r-n)*l^2*y^(r+8)*3985034625*((m/19:ℤ):V),?_,by simp [hl]⟩
      rw [show w^r=w^(n-9)*w^9*w^(r-n) by rw [← pow_add,← pow_add];congr 1;omega,
        hb,div19 hm,hp]
      linear_combination (w^(r-n)*l^2*y^(r+8)*3985034625*((m/19:ℤ):V))*ha
    rw [if_neg (by omega),amount]
    refine ⟨A*w^(i+r-n)*l*y^r*x^(i-1)*(m:V),?_,by simp [hl]⟩
    conv_lhs =>
      rw [show r+i=n-9+9+(i+r-n) by omega,pow_add w,pow_add w,hb,
        show x^i=x^(i-1)*x by rw [← pow_succ,Nat.sub_add_cancel (by omega)]]
    linear_combination (w^(i+r-n)*l*y^r*x^(i-1)*(m:V))*ha
  · by_cases hi : i=0
    · subst i
      have hm := hf rfl (.inl rfl)
      rw [if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),
        amount,pow_zero,mul_one,pow_one]
      refine ⟨A*w^(9+r-n)*l*y^(r+8)*3985034625*((m/19:ℤ):V),?_,by simp [hl]⟩
      rw [Nat.add_zero,show w^r=w^(n-9)*w^(9+r-n) by rw [← pow_add];congr 1;omega,div19 hm,hp]
      linear_combination (w^(9+r-n)*l*y^(r+8)*3985034625*((m/19:ℤ):V))*ha
    refine ⟨A*w^(i+9+r-n)*y^r*x^(i-1)*(m:V),?_,?_⟩
    · conv_lhs =>
        rw [show r+i=n-9+(i+9+r-n) by omega,pow_add w,pow_one,
          show x^i=x^(i-1)*x by rw [← pow_succ,Nat.sub_add_cancel (by omega)]]
      linear_combination (w^(i+9+r-n)*y^r*x^(i-1)*(m:V))*ha
    by_cases he : i+9*1+r=n
    · rw [if_pos (by omega),amount,vectorB,if_pos (by omega),intmod,
        show i+9+r-n=0 by omega,show n-10-(i-1)=r by omega,pow_zero,mul_one]
      simp only [map_mul,map_pow,map_intCast]
    rw [if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),amount]
    simp [hw,zero_pow (by omega : i+9+r-n≠0)]
  · rw [if_neg (by omega)]
    by_cases hi : i=0 ∨ i+18+r≤20
    · have hm : 19 ∣ m := hi.elim (fun h => hf h (.inr rfl)) (fun h => he rfl h)
      rw [if_neg (by omega),if_neg (by omega),if_neg (by omega),amount]
      refine ⟨A*w^(r+i+9-(n-9))*y^(r+8)*x^i*3985034625*((m/19:ℤ):V),?_,
        by simp [hw,zero_pow (by omega : r+i+9-(n-9)≠0)]⟩
      rw [div19 hm,hp]
      have hpow : w^(r+i)*b*l=w^(n-9)*w^(r+i+9-(n-9)) := by
        rw [mul_assoc,← hb,← pow_add,← pow_add,Nat.add_sub_of_le (by omega)]
      linear_combination (y^(r+8)*x^(i+1)*b*3985034625*((m/19:ℤ):V))*hpow+
        (w^(r+i+9-(n-9))*y^(r+8)*x^i*3985034625*((m/19:ℤ):V))*ha
    refine ⟨B*w^(r+i-3)*y^r*x^(i-1)*(m:V),?_,?_⟩
    · conv_lhs =>
        rw [show r+i=3+(r+i-3) by omega,pow_add w,
          show x^i=x^(i-1)*x by rw [← pow_succ,Nat.sub_add_cancel (by omega)]]
      linear_combination (w^(r+i-3)*y^r*x^(i-1)*(m:V))*hc
    by_cases h0 : i+18+r=21
    · rw [if_pos (by omega),amount,vectorB,if_neg (by omega),if_pos (by omega),intmod,
        show 12-(i+9)=r by omega,show i+9-10=i-1 by omega,
        show r+i-3=0 by omega,pow_zero,mul_one]
      simp only [map_mul,map_pow,map_intCast]
    rw [if_neg (by omega),if_neg (by omega),if_neg (by omega),amount]
    simp [hw,zero_pow (by omega : r+i-3≠0)]
  have hi : i=0 := by omega
  have hr : r=0 := by omega
  subst i r
  refine ⟨H*(m:V),?_,?_⟩
  · simp [hh,mul_assoc]
  rw [if_neg (by omega),if_neg (by omega),if_pos rfl,amount]
  simp [vectorB,intmod]

end MF01.Hermite19.Jets.Even
