import NLA.MF01.ContactLaterTerms

/-! A product identity before reduction. In particular the mixed
term from the two thirteenth coefficients is kept exactly. -/
open Polynomial IsLocalRing
namespace MF01.LastGate.ContactLift.Pair
open Local

variable {R : Type*} [CommRing R]

noncomputable def err13 (R : Type*) [CommRing R] : R[X] :=
  X-6*X^2+22*X^3-55*X^4+99*X^5-132*X^6+132*X^7-99*X^8+
    55*X^9-22*X^10+6*X^11-X^12

lemma frob_error : (X-1:R[X])^13=X^13-1+C 13*err13 R := by
  rw [err13,map_ofNat]
  ring

lemma product_expand {Q R' A B U W L M : R[X]} {p q δ r i j l : R}
    (hQ : Q=X^13*U+C l*X^12) (hR : R'=(X-1)^13*W)
    (hA : A^2=Q+C p*U+C δ*L) (hB : B^2=R'+C q*W+C δ*M)
    (hs : p+q=δ*r) (hi : 13*p=δ*i) (hj : l*q=δ*j) :
    (A*B)^2=Q*R'+C (-p+p*q)*(U*W)+C δ*
      (L*B^2+M*(Q+C p*U)+C r*X^13*(U*W)+
       C i*err13 R*(U*W)+C j*X^12*W) := by
  have h1 : (A*B)^2=Q*R'+C p*U*R'+C q*W*Q+C p*C q*(U*W)+
      C δ*(L*B^2+M*(Q+C p*U)) := by
    rw [mul_pow,hA,hB]
    ring
  have h2 : C p*U*R'+C q*W*Q=
      C (p+q)*X^13*(U*W)-C p*(U*W)+C (13*p)*err13 R*(U*W)+C (l*q)*X^12*W := by
    rw [hQ,hR,frob_error,map_add,map_mul,map_mul]
    ring
  rw [h1,add_assoc (Q*R') (C p*U*R'),h2,hs,hi,hj,map_add,map_neg]
  simp only [map_mul]
  ring

variable {V : ValuationSubring AlgClosureReal}
local notation "π" => residue V
variable {a b v w d δ f g h s p q : V}

lemma small_errors (hs : Small a w d) (h1 : d∣p) (h2 : d∣q)
    (ht : δ∣13*a^9) (hw : δ∣a^9*w) :
    (∃ i, 13*p=δ*i ∧ π i=0) ∧ (∃ j, 4*(a^2*w)*q=δ*j ∧ π j=0) := by
  obtain ⟨Z,hZ,hz⟩ := hs.value
  obtain ⟨x,hx⟩ := ((residue_ne_zero_iff_isUnit _).mp hz).exists_right_inv
  have hd : d=a^13*x := by rw [hZ,mul_assoc,hx,mul_one]
  obtain ⟨r,rfl⟩ := h1
  obtain ⟨s,rfl⟩ := h2
  obtain ⟨t,ht⟩ := ht
  obtain ⟨u,hu⟩ := hw
  refine ⟨⟨t*a^4*x*r,?_,by simp [hs.small]⟩,⟨u*a^6*x*s*4,?_,by simp [hs.small]⟩⟩
  · rw [hd]
    linear_combination a^4*x*r*ht
  rw [hd]
  linear_combination 4*a^6*x*s*hu

variable [CharP (ResidueField V) 13]

theorem layer (hd : d≠0) (hd0 : π d=0) (ha : Small a w d) (hb : Small b v d)
    (hp : Z7 a (a^2*w)=d*p) (hq : Z8 b (b^2*v)=d*q)
    (hf : F7 a (a^2*w)=δ*f) (hg : G7 a (a^2*w)=δ*g)
    (hh : F8 b (b^2*v)=δ*h) (hs : d*p+d*q=δ*s) :
    ∃ J : V[X],
      (rx a w*ry b v)^2=qx a w*qy b v+C (-(d*p)+d*p*(d*q))*(ax a*ay b v)+C δ*J ∧
      J.map π=(C (π f)*X^6+C (π g)*X^5)*(X-1)^16+C (π h)*(X-1)^7*X^14+
        C (π s)*X^13*(X*(X-1)^3) := by
  obtain ⟨h1,h2⟩ := bound_left ha.shape (show δ∣_ from ⟨f,hf⟩) ⟨g,hg⟩
  have h3 : δ∣13*b^9 := h1.trans (mul_dvd_mul_left _ (pow_dvd_pow_of_dvd
    (eq_order hd ha.value hb.value) _))
  have h4 := bound_right hb.shape (show δ∣_ from ⟨h,hh⟩) h3
  obtain ⟨L,hL,hL0⟩ := low_x ha.small hp hf hg h1 h2
  obtain ⟨M,hM,hM0⟩ := low_y hb.small hq hh h3 h4
  obtain ⟨⟨i,hi,hi0⟩,⟨j,hj,hj0⟩⟩ :=
    small_errors ha (dvd_mul_right d p) (dvd_mul_right d q) h1 h2
  refine ⟨_,product_expand (qx_eq a w) (qy_eq b v) hL hM hs hi hj,?_⟩
  simp only [Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_add,Polynomial.map_C,
    hL0,hM0,ry0 hb.small,qx0 ha.small,ax0 ha.small,ay0 hb.small,
    Polynomial.map_X,map_mul,hd0,zero_mul,hi0,hj0,map_zero,add_zero]
  ring

end MF01.LastGate.ContactLift.Pair
