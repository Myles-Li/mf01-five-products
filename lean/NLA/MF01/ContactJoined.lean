import NLA.MF01.ContactPairPack

/-! An actual program gives a quadratic outer factor modulo its
value difference. Its reduction is the square of the outside root. -/
open Polynomial IsLocalRing
namespace MF01.LastGate.ContactLift.Pair
variable {V : ValuationSubring AlgClosureReal}
local notation "π" => residue V
variable {a w b v : V} {t : ResidueField V}

structure Joined (c : IntegralUnit V 12 14) (a w b v : V) (t : ResidueField V)
    (W H : V[X]) : Prop where
  equation : c.P=qx a w*qy b v*W+C c.θ*H
  image : W.map π=(X-C (t+1))^2
  degree : W.natDegree≤2
  left : X^7∣H.map π
  right : (X-1)^8∣H.map π-1

lemma join (c : IntegralUnit V 12 14)
    (hP : c.reduce.P=(X^7*(X-1)^8*(X-C (t+1)))^2) (h0 : π c.θ=0)
    (ha : π a=0) (hb : π b=0)
    (hl : qx a w∣c.P) (hr : qy b v∣c.P-C c.θ) :
    ∃ W H, Joined c a w b v t W H := by
  have hq := monic_qx a w
  have hy := monic_qy b v
  have hm := hq.mul hy
  have him : (qx a w*qy b v).map π=X^14*(X-1)^16 := by
    rw [Polynomial.map_mul,qx0 ha,qy0 hb]
  obtain ⟨hdeg,hi⟩ := product_ne hm him (by decide)
  have hc : IsCoprime ((qx a w).map π) ((qy b v).map π) := by
    rw [qx0 ha,qy0 hb];exact coprime01.pow
  obtain ⟨H,W,he,hx,hy,hH⟩ := join_mod c.ne hq hy hi hc hl hr
  refine ⟨W,H,he,?_,?_,?_,?_⟩
  · change c.P.map π=_ at hP
    rw [he,Polynomial.map_add,Polynomial.map_mul,him,Polynomial.map_mul,Polynomial.map_C,
      h0,map_zero,zero_mul,add_zero,mul_pow,mul_pow,← pow_mul,← pow_mul] at hP
    exact mul_left_cancel₀ (show X^14*(X-1:(ResidueField V)[X])^16≠0 from
      him ▸ (hm.map π).ne_zero) hP
  · by_cases hw : W=0
    · simp [hw]
    have ht : (qx a w*qy b v*W).natDegree≤32 := by
      rw [show qx a w*qy b v*W=c.P-C c.θ*H by rw [he,add_sub_cancel_right]]
      exact (natDegree_sub_le _ _).trans (max_le c.prog.degP
        ((natDegree_C_mul_le _ _).trans (by omega)))
    rw [natDegree_mul hm.ne_zero hw,hdeg] at ht
    omega
  · have hh := Polynomial.map_dvd π hx
    rw [qx0 ha] at hh
    exact (pow_dvd_pow _ (by decide : 7≤14)).trans hh
  have hh := Polynomial.map_dvd π hy
  rw [qy0 hb,Polynomial.map_sub,Polynomial.map_one] at hh
  exact (pow_dvd_pow _ (by decide : 8≤16)).trans hh

noncomputable def correction (a b v d p q : V) (W : V[X]) :=
  C (-p+p*(d*q))*(ax a*ay b v)*W

lemma correction_degree {d p q : V} {W : V[X]} (hW : W.natDegree≤2) :
    (correction a b v d p q W).natDegree≤6 := by
  rw [correction]
  apply (natDegree_mul_le).trans
  refine Nat.add_le_add (show _≤4 from ?_) hW
  exact (natDegree_C_mul_le _ _).trans (natDegree_mul_le.trans
    (Nat.add_le_add (deg_ax _) (deg_ay _ _)))

lemma correction_zero {d p q : V} {W : V[X]} {z : ResidueField V}
    (ha : π a=0) (hb : π b=0) (hd : π d=0) (hp : π p= -z)
    (hW : W.map π=(X-C (t+1))^2) :
    (correction a b v d p q W).map π=C z*base t := by
  rw [correction,Polynomial.map_mul,Polynomial.map_mul,Polynomial.map_C,Polynomial.map_mul,
    ax0 ha,ay0 hb,hW,map_add,map_neg,map_mul,map_mul,hd,hp,neg_neg,zero_mul,mul_zero,
    add_zero,base,mul_assoc]

end MF01.LastGate.ContactLift.Pair
