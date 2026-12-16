import NLA.MF01.Chart7

/-! Normalize by a unit. For the translated square choose the sign
of the square root explicitly, in every extension of the residue field. -/
open IsLocalRing
namespace MF01.Whole7
open Hermite19 (K)
variable {V : ValuationSubring K}
local notation "π" => residue V

def Pure (V : ValuationSubring K) : Prop :=
  ∃ z a b c : V, z ≠ 0 ∧ residue V z = 0 ∧ residue V a = 0 ∧ residue V b = 0 ∧ residue V c = 0 ∧
    Zeros ⟨z,a,b,c,1⟩

def Square (V : ValuationSubring K) : Prop :=
  ∃ z u x y : V, z ≠ 0 ∧ residue V z = 0 ∧ (residue V u = 0 ∨ residue V u = 2) ∧
    residue V x = 0 ∧ residue V y = 0 ∧ Zeros ⟨z,2*u,u^2+2,2*u+x,1+y⟩

lemma pure_case {z a b c d : V} (hz : z≠0) (h0 : π z=0)
    (hp : Zeros ⟨z,a,b,c,d⟩) (ha : π a=0) (hb : π b=0) (hc : π c=0) (hd : π d≠0) :
    Pure V := by
  obtain ⟨p,hp'⟩ := ((residue_ne_zero_iff_isUnit _).mp hd).exists_right_inv
  obtain ⟨q,hq⟩ := ring_root p (by decide : 0<4)
  have hqd : q^4*d=1 := by rw [hq,mul_comm,hp']
  have hne : q≠0 := by intro he; simp [he] at hqd
  have h := hp.stretch_by q
  unfold stretch at h
  rw [hqd] at h
  exact ⟨_,_,_,_,mul_ne_zero hne hz,by simp [h0],by simp [ha],by simp [hb],by simp [hc],h⟩

variable [CharP (ResidueField V) 7]

lemma scale_choice {a b : V}
    (hs : (π a=0 ∧ π b≠0) ∨ (π a≠0 ∧ π b=3*(π a)^2)) :
    ∃ q : V, q≠0 ∧ q^2*(4*b-a^2)=8 ∧ (π a≠0 → π q*π a=4) := by
  have h7 := seven_zero (V:=V)
  have h4 : (4:ResidueField V)≠0 := Sat7.four_ne
  have hu : IsUnit (4*b-a^2) := by
    rw [← residue_ne_zero_iff_isUnit,map_sub,map_mul,map_pow,map_ofNat]
    rcases hs with ⟨ha,hb⟩|⟨ha,hb⟩
    · simpa only [ha,zero_pow (by decide : 2≠0),sub_zero] using mul_ne_zero h4 hb
    · rw [hb,show 4*(3*(π a)^2)-(π a)^2=4*(π a)^2 by linear_combination (π a)^2*h7]
      exact mul_ne_zero h4 (pow_ne_zero _ ha)
  obtain ⟨v,hv⟩ := hu.exists_right_inv
  obtain ⟨q,hq⟩ := ring_root (8*v) (by decide : 0<2)
  have hq' : q^2*(4*b-a^2)=8 := by rw [hq,mul_assoc,mul_comm v,hv,mul_one]
  have hn : q≠0 := by
    intro he
    rw [he,zero_pow (by decide : 2≠0),zero_mul] at hq'
    have he' := congrArg π hq'
    rw [map_zero,map_ofNat] at he'
    apply zero_ne_one (α:=ResidueField V)
    linear_combination he'+h7
  rcases hs with ⟨ha,_⟩|⟨ha,hb⟩
  · exact ⟨q,hn,hq',fun h => (h ha).elim⟩
  have he := congrArg π hq'
  simp only [map_pow,map_sub,map_mul,map_ofNat,hb] at he
  have hs2 : (π q*π a)^2=(4:ResidueField V)^2 := by
    apply mul_left_cancel₀ h4
    linear_combination he - ((π q*π a)^2+8)*h7
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hs2 with ht|ht
  · exact ⟨q,hn,hq',fun _ => ht⟩
  · exact ⟨-q,neg_ne_zero.mpr hn,by rw [neg_sq,hq'],fun _ => by rw [map_neg,neg_mul,ht,neg_neg]⟩

end MF01.Whole7
