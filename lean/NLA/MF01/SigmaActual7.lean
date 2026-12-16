import NLA.MF01.SigmaTable7
import NLA.MF01.SigmaUnique7

/-! From a true solution to three linear combinations in any quotient
that kills all terms beyond the prescribed two weight bounds. -/
open IsLocalRing
namespace MF01.Whole7.SigmaJet
open PureChart
open Hermite19 (K)

variable {R S : Type*} [CommRing R] [CommRing S]

lemma map_total (φ : R →+* S) (s w y : R) (f : Sum) :
    φ (total s w y f)=total (φ s) (φ w) (φ y) f := by
  induction f with
  | nil => simp [total]
  | cons t ts ih => rw [total,map_add,ih,total];simp only [atomVal,map_mul,map_pow,map_intCast]

lemma map_point (φ : R →+* S) (s w y : R) (p : Approx) :
    send φ (point s w y p)=point (φ s) (φ w) (φ y) p := by
  simp only [point,send,map_total]

lemma tab_zero (y : R) (k : Bool) : point 0 0 y (tab k) =
    ⟨0,0,if k then y else 0,0,0⟩ := by
  cases k <;> simp [tab,point,total,atomVal]

lemma valid {s w y : R} {k : Bool} (hs : s^6=7) (hy : y^6=26) (h : Small k s w)
    {f : Terms} {g : Sum} (hc : check k (expand k (tab k) f) g=true) :
    eval (point s w y (tab k)) f = total s w y g := by
  rw [← expand_val y h,check_sound h hs hy hc]

variable {V : ValuationSubring K} [CharP (ResidueField V) 7]
local notation "π" => residue V

def Output (k : Bool) (s w y : R) (I : Ideal R) : Prop :=
  total s w y (result17 k)∈I ∧ total s w y (result21 k)∈I ∧ total s w y (result25 k)∈I

theorem actual {s w y a b c : V} {k : Bool} (I : Ideal V)
    (h : Small k (Ideal.Quotient.mk I s) (Ideal.Quotient.mk I w))
    (hs : s^6=7) (hy : y^6=26) (hs0 : π s=0) (hw0 : π w=0)
    (ha : π a=0) (hb : π b=(if k then π y else 0)) (hc : π c=0)
    (he : SEqs k ⟨w,a,b,c,s⟩) : Output k s w y I := by
  let φ := Ideal.Quotient.mk I
  let x : Terms19.Point V := ⟨w,a,b,c,s⟩
  let u := point s w y (tab k)
  have hs' : (φ s)^6=7 := by rw [← map_pow,hs,map_ofNat]
  have hy' : (φ y)^6=26 := by rw [← map_pow,hy,map_ofNat]
  have hm : send π u=⟨0,0,if k then π y else 0,0,0⟩ := by
    unfold u
    rw [map_point,hs0,hw0,tab_zero]
  simp only [send,Terms19.Point.mk.injEq] at hm
  have ht {f : Terms} {g : Sum} (hv : check k (expand k (tab k) f) g=true) :
      φ (eval u f) = φ (total s w y g) := by
    rw [← eval_send,map_total]
    unfold u
    rw [map_point,valid hs' hy' h hv]
  have hr {f : Terms} {g : Sum} (hv : check k (expand k (tab k) f) g=true)
      (hg : g=[]) : eval u f∈I := by
    have h' := ht hv
    rw [hg,total,map_zero] at h'
    exact Ideal.Quotient.eq_zero_iff_mem.mp h'
  have same : send φ x=send φ u := sigma_unique I hw0 hs0 he
    (ha.trans hm.2.1.symm) (hb.trans hm.2.2.1.symm) (hc.trans hm.2.2.2.1.symm)
    (hr (cert9 k) (by cases k <;> rfl))
    (hr (cert18 k) (by cases k <;> rfl))
    (hr (cert19 k) (by cases k <;> rfl))
  have lift {f : Terms} {g : Sum} (hv : check k (expand k (tab k) f) g=true)
      (hf : eval x f=0) : total s w y g∈I := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change φ (total s w y g)=0
    rw [← ht hv,← eval_send,← same,eval_send,hf,map_zero]
  exact ⟨lift (cert17 k) he.2.1,lift (cert21 k) he.2.2.2.2.1,lift (cert25 k) he.2.2.2.2.2⟩

end MF01.Whole7.SigmaJet
