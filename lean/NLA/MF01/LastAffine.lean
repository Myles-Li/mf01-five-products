import NLA.MF01.LastRoot
import NLA.MF01.Translation
import NLA.MF01.ReduceSix

/-! The last-gate parameter survives affine changes of variable.
Translation has to move the quotient constant into the remainder. -/
open Polynomial
namespace MF01
variable {K : Type*} [Field K] {P S B L E A : K[X]} {u v : K}

lemma LowPart.translate (h : LowPart B A) (hB : B.natDegree≤8) (ht : B.coeff 8=1)
    (a : K) : LowPart (taylor a B) (taylor a A) := by
  refine ⟨by rw [natDegree_taylor];exact h.deg,?_⟩
  rw [Six.next_translate a h.deg,Six.next_translate a hB,Six.top_translate a h.deg,ht]
  norm_num
  rw [mul_add,h.skew]
  ring

lemma Six.lowL (h : Six P S B L E) : LowPart B L := ⟨h.degL,h.skewL⟩

lemma LastRoot.translate (h : LastRoot S B L E u v) (hs : Six P S B L E) (a : K) :
    LastRoot (taylor a S) (taylor a B)
      (taylor a L - C (L.eval a)) (taylor a E + taylor a B * C (L.eval a)) u v := by
  let F := lastForm S B L E u v
  let t := L.eval a
  have h0 : LowPart B (rem8 B F) := h
  have ht := (h0.translate hs.degB hs.topB a).add
    ((hs.lowL.translate hs.degB hs.topB a).scale (-2*v^2*t))
  have ht' := ht.add (LowPart.const (taylor a B) (v^2*t^2))
  have he : lastForm (taylor a S) (taylor a B) (taylor a L - C t)
       (taylor a E+taylor a B*C t) u v =
      taylor a (rem8 B F)+C (-2*v^2*t)*taylor a L+C (v^2*t^2) +
        C (F.coeff 8-2*u*v*t)*taylor a B := by
    simp only [F,rem8,lastForm,map_sub,map_add,taylor_mul,taylor_pow,taylor_C]
    simp only [map_mul,map_pow,map_neg,map_ofNat]
    ring
  unfold LastRoot
  rw [he]
  exact ht'.project ((Six.top_translate a hs.degB).trans hs.topB) _

lemma FullRows.translate (h : FullRows P S B L E) (a : K) :
    FullRows (taylor a P) (taylor a S) (taylor a B)
      (taylor a L - C (L.eval a)) (taylor a E + taylor a B * C (L.eval a)) := by
  obtain ⟨u,v,hn,he⟩ := h.root
  exact ⟨h.toSix.translate a,u,v,hn,he.translate h.toSix a⟩

lemma LowPart.dilate (h : LowPart B A) (hb : B.natDegree≤8) (z : K) :
    LowPart (dil z 8 B) (dil z 48 A) := by
  have hd : A.natDegree≤48 := h.deg.trans (by decide)
  refine ⟨(dil_deg _ _ _).trans h.deg,?_⟩
  rw [dil_coeff z hd,dil_coeff z hb,dil_coeff z hd,← mul_assoc,h.skew]
  norm_num
  ring

lemma form_weight (hs : Six P S B L E) (z u v : K) :
    lastForm (dil z 16 S) (dil z 8 B) (dil z 24 L) (dil z 32 E) (z^16*u) v =
      dil z 48 (lastForm S B L E u v) := by
  have hL : L.natDegree≤24 := hs.degL.trans (by decide)
  have hE : E.natDegree≤32 := hs.degE.trans (by decide)
  have hJ : (B^2-S).natDegree≤16 := hs.degJ.trans (by decide)
  have h1 : (C (u^2)*(B^2-S)).natDegree≤48 :=
    (natDegree_C_mul_le _ _).trans (hJ.trans (by decide))
  have h2 : (C (2*u*v)*E).natDegree≤48 :=
    (natDegree_C_mul_le _ _).trans (hE.trans (by decide))
  have h3 : (L^2).natDegree≤48 := by rw [sq];exact natDegree_mul_le_of_le hL hL
  have h4 : (C (v^2)*L^2).natDegree≤48 := (natDegree_C_mul_le _ _).trans h3
  rw [lastForm,lastForm,dil_add z ((natDegree_sub_le _ _).trans (max_le h1 h2)) h4,
    dil_sub z h1 h2,dil_mul z (show (C (u^2)).natDegree≤32 by simp) hJ,
    dil_mul z (show (C (2*u*v)).natDegree≤16 by rw [natDegree_C];decide) hE,
    dil_mul z (show (C (v^2)).natDegree≤0 by simp) h3,dil_C,dil_C,dil_C,
    show (dil z 8 B)^2-dil z 16 S=dil z 16 (B^2-S) from dil_sq_sub z hs.degB hs.degS,
    show dil z 48 (L^2)=(dil z 24 L)^2 by rw [sq,sq,dil_mul z hL hL]]
  rw [show (z^16*u)^2=u^2*z^32 by ring,show 2*(z^16*u)*v=2*u*v*z^16 by ring,pow_zero,mul_one]

lemma LastRoot.dilate (h : LastRoot S B L E u v) (hs : Six P S B L E) (z : K) :
    LastRoot (dil z 16 S) (dil z 8 B) (dil z 24 L) (dil z 32 E) (z^16*u) v := by
  let F := lastForm S B L E u v
  have hh : LowPart B (rem8 B F) := h
  have h1 : (rem8 B F).natDegree≤48 := hh.deg.trans (by decide)
  have h2 : (C (F.coeff 8)*B).natDegree≤48 :=
    (natDegree_C_mul_le _ _).trans (hs.degB.trans (by decide))
  have he : dil z 48 F=dil z 48 (rem8 B F)+C (F.coeff 8*z^40)*dil z 8 B := by
    rw [← dil_C,← dil_mul z (show (C (F.coeff 8)).natDegree≤40 by simp) hs.degB,
      ← dil_add z h1 h2,rem8,sub_add_cancel]
  rw [LastRoot,form_weight hs,he]
  exact (hh.dilate hs.degB z).project (hs.dilate z).topB _

lemma FullRows.dilate (h : FullRows P S B L E) {z : K} (hz : z≠0) :
    FullRows (dil z 32 P) (dil z 16 S) (dil z 8 B) (dil z 24 L) (dil z 32 E) := by
  obtain ⟨u,v,hn,he⟩ := h.root
  exact ⟨h.toSix.dilate z,z^16*u,v,hn.imp_left (mul_ne_zero (pow_ne_zero _ hz)),
    he.dilate h.toSix z⟩

lemma FullRows.shift (h : FullRows P S B L E) (r : K) :
    FullRows (P+C r) S B L (E-C r) := by
  obtain ⟨u,v,hn,he⟩ := h.root
  have hs : lastForm S B L (E-C r) u v = lastForm S B L E u v + C (2*u*v*r) := by
    simp only [lastForm,map_mul];ring
  refine ⟨h.toSix.shift r,u,v,hn,?_⟩
  rw [LastRoot,hs,rem8,coeff_add,coeff_C,if_neg (by decide),add_zero,add_sub_right_comm]
  exact LowPart.add he (LowPart.const _ _)

end MF01
