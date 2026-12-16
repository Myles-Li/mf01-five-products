import NLA.MF01.ContactSingleRead

/-! Read polynomial identities from the compressed model over F[X].
No evaluation at a finite set of field elements is used. -/
open Polynomial
namespace MF01.LastGate.ContactLift.Single
open Digits13 Digits13.Form CrossLift
variable {F : Type*} [Field F] [CharP F 13] (a b : F)
local notation "ι" => (algebraMap F[X] (FractionRing F[X]))
local instance : CharP (FractionRing F[X]) 13 :=
  CharP.of_ringHom_of_ne_zero ((ι).comp C) 13 (by decide)

def Assign (p : Form) (P : F[X]) : Prop :=
  ev (ι (C a)) (ι (C b)) (ι X) p=ι P

omit [CharP F 13] in
lemma assign_stk (p : Tables) : Assign a b (stk p) (poly a b p) := eval_stk a b ι p

lemma assign_J : Assign a b (X₃^13-Data.tf) (J F) := by
  simp only [Assign,Data.tf,J,T,ev_sub,ev_mul,ev_pow,ev_one,ev_X₃,map_sub,map_mul,map_pow,map_one]

namespace Model
variable {m : Model} {s h r disc f g z : Form}
variable {P S B L E H N R : F[X]}

lemma read_split {t : Form} {l e : Tables} {A : F[X]}
    (ht : m.Divides t l e) (ha : Assign a b t A) :
    Split (poly a b m.b) A (poly a b l) (poly a b e) := by
  have he := ht.1.eq (ι (C a)) (ι (C b)) (ι X)
  unfold Assign at ha
  rw [ha,ev_add,ev_mul,eval_stk,eval_stk,eval_stk,← map_mul,← map_add] at he
  exact ⟨IsFractionRing.injective F[X] (FractionRing F[X]) he,
    by rw [poly_coeff,ht.2.1,ev_zero],Data.length_bound _ _ _ ht.2.2⟩

namespace Correct
variable (hc : m.Correct s h r disc f g z)
include hc

lemma columns (hh : Assign a b h H) :
    Columns (poly a b m.b) H (poly a b m.n) (vals a b m.l) (vals a b m.e) :=
  ⟨read_split a b hc.div0 (assign_J a b),read_split a b hc.div1 hh,
    read_split a b hc.div2 (assign_stk _ _ _)⟩

lemma remainder (hh : Assign a b h H) (hr : Assign a b r R) :
    H ∣ R-poly a b m.n := by
  have he := hc.rem.eq (ι (C a)) (ι (C b)) (ι X)
  unfold Assign at hh hr
  rw [hr,ev_add,ev_mul,hh,eval_stk,eval_stk,← map_mul,← map_add] at he
  exact ⟨poly a b m.d,sub_eq_of_eq_add (IsFractionRing.injective F[X] (FractionRing F[X]) he)⟩

lemma read_k (hs : Assign a b s S) : poly a b m.b^2=S+poly a b m.k := by
  have he := hc.fourth.eq (ι (C a)) (ι (C b)) (ι X)
  unfold Assign at hs
  rw [ev_pow,eval_stk,ev_add,hs,eval_stk,← map_pow,← map_add] at he
  exact IsFractionRing.injective F[X] (FractionRing F[X]) he

lemma octic (hs : Assign a b s S) (hp : Six P S B L E) : B=poly a b m.b := by
  let M := poly a b m.b
  have h8 : M.coeff 8=1 := by rw [show M=_ from rfl,poly_coeff,hc.top,ev_one]
  have hm : (B+M).natDegree=8 := natDegree_eq_of_le_of_coeff_ne_zero
    (natDegree_add_le_of_degree_le hp.degB (Data.length_bound a b _ hc.lengths.1))
    (by rw [coeff_add,hp.topB,h8,one_add_one_eq_two];exact two_unit13)
  have hd : (B^2-M^2).natDegree≤7 := by
    rw [show M=_ from rfl,hc.read_k a b hs,← sub_sub]
    exact (natDegree_sub_le _ _).trans (max_le (hp.degJ.trans (by decide))
      (Data.length_bound a b _ hc.lengths.2.1))
  change B=M
  by_contra hn
  rw [sq_sub_sq,natDegree_mul (ne_zero_of_natDegree_gt (by omega : 0<(B+M).natDegree))
    (sub_ne_zero.mpr hn),hm] at hd
  omega

lemma vanish {L' E' A : F[X]} (hs : Assign a b s S) (hh : Assign a b h H)
    (hp : Six P S B L E) (ht : Tail S B A L' E') (ha : Three H (poly a b m.n) A)
    (hn : ev a b 0 disc≠0) :
    ev a b 0 f=0 ∧ ev a b 0 g=0 ∧ ev a b 0 z=0 := by
  have hb := hc.octic a b hs hp
  have hd := hp.degJ
  have he := natDegree_eq_of_le_of_coeff_ne_zero hp.degB (hp.topB.trans_ne one_ne_zero)
  rw [hb] at hd ht he
  have hk : poly a b m.b^2-S=poly a b m.k := by rw [hc.read_k a b hs,add_sub_cancel_left]
  have ht' := (hc.columns a b hh).force he ha ht
  rw [mixed a b m m.l m.sumL hc.comL,mixed a b m m.e m.sumE hc.comE] at ht'
  obtain ⟨_,_,hq⟩ := hc.square
  obtain ⟨hg,hr⟩ := tests a b m hk (stk_pow a b hq) ht'
  rw [hc.minor.eq a b 0] at hg
  rw [hc.result.eq a b 0] at hr
  rw [hk] at hd
  have hf := coeff_eq_zero_of_natDegree_lt (hd.trans_lt (by decide : 6<7))
  rw [poly_coeff,hc.seventh.eq a b 0,ev_mul] at hf
  exact ⟨(mul_eq_zero.mp hf).resolve_left hn,hg,hr⟩

end Correct
end Model
end MF01.LastGate.ContactLift.Single
