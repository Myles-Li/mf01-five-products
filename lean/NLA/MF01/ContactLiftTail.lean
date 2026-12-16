import NLA.MF01.ContactLiftTrace
import NLA.MF01.FirstOrder
import NLA.MF01.LastProjection

/-! Change the scale of the whole gap before reduction. Rescaling the
last homogeneous coordinates preserves the common root, even if both
coordinates after the initial change become nonunits. -/
open Polynomial IsLocalRing
namespace MF01.LastGate.ContactLift
variable {R K : Type*} [CommRing R] [Field K] {V : ValuationSubring K}
variable {S B A L E : R[X]}
local notation "π" => residue V
local notation "ι" => V.subtype

structure Tail (S B A L E : R[X]) : Prop extends TailSpace B L E where
  equation : A=B*L+E
  root : ∃ u v : R, (u≠0 ∨ v≠0) ∧ LastRoot S B L E u v

lemma Tail.det [IsDomain R] (h : Tail S B A L E) :
    det3 (rows S B L E .sixth) (rows S B L E .fifth) (rows S B L E .skew)=0 := by
  obtain ⟨u,v,hn,hr⟩ := h.root
  exact det_zero hn (eval_rows hr _) (eval_rows hr _) (eval_rows hr _)

lemma change_root {d u v : R} (h : LastRoot S B (C d*L) (C d*E) u v) :
    LastRoot S B L E u (d*v) := by
  have he : lastForm S B L E u (d*v)=lastForm S B (C d*L) (C d*E) u v := by
    simp only [lastForm,map_mul,map_pow]
    ring
  rwa [LastRoot,he]

lemma reduce_pair {S B L E : V[X]} {u v : V} (hn : u≠0 ∨ v≠0)
    (h : LastRoot S B L E u v) :
    ∃ x y : ResidueField V, (x≠0 ∨ y≠0) ∧
      LastRoot (S.map π) (B.map π) (L.map π) (E.map π) x y := by
  have hinj : Function.Injective ι := Subtype.val_injective
  have hn' : ι u≠0 ∨ ι v≠0 := by simpa only [Ne,map_eq_zero_iff ι hinj] using hn
  obtain ⟨t,x,y,hxy,hx,hy⟩ := normalize_pair V hn'
  have hh := (h.map ι).scale t
  rw [← hx,← hy] at hh
  refine ⟨π x,π y,?_,(LastRoot.reflect_map ι hinj hh).map π⟩
  rcases hxy with he|he
  · exact .inl (by rw [he,map_one];exact one_ne_zero)
  exact .inr (by rw [he,map_one];exact one_ne_zero)

theorem scaled_tail {a b : ℕ} (c : IntegralUnit V a b)
    {d : V} {Z : V[X]} (hd : d≠0) (hg : c.S^2-c.P=C d*Z) :
    ∃ L E : (ResidueField V)[X], Tail (c.S.map π) (c.B.map π) (Z.map π) L E := by
  obtain ⟨⟨L,hL⟩,⟨E,hE⟩⟩ := c.prog.toSix.tail_divisible (show C d∣c.S^2-c.P from ⟨Z,hg⟩)
  have ht : TailSpace c.B c.L c.E :=
    ⟨c.prog.degL,c.prog.zeroL,c.prog.skewL,c.prog.degE,c.prog.skewE⟩
  rw [hL,hE] at ht
  have he : Z=c.B*L+E := by
    apply mul_left_cancel₀ (C_ne_zero.mpr hd)
    rw [← hg,c.prog.quotient,hL,hE]
    ring
  obtain ⟨u,v,hn,hr⟩ := c.prog.full.root
  rw [hL,hE] at hr
  exact ⟨L.map π,E.map π,(ht.cancel hd).map π,
    by rw [he,Polynomial.map_add,Polynomial.map_mul],
    reduce_pair (hn.imp_right (mul_ne_zero hd)) (change_root hr)⟩

theorem coprime_tail [CharP (ResidueField V) 13] (c : IntegralUnit V 12 14)
    {D : (ResidueField V)[X]} (hs : c.S.map π=T (ResidueField V)*D)
    (hc : IsCoprime (T (ResidueField V)) D) :
    ∃ L E : (ResidueField V)[X], Tail (c.S.map π) (c.B.map π) (J (ResidueField V)) L E := by
  obtain ⟨d,u,A,hd,ht,hg,hu,he⟩ := first c hs hc
  obtain ⟨l,hl⟩ := ((residue_ne_zero_iff_isUnit u).mp hu).exists_left_inv
  let Z := C (-l)*A
  have hz : c.S^2-c.P=C (-c.θ)*Z := by
    rw [hg,ht,show Z=C (-l)*A from rfl,← mul_assoc,← map_mul,
      show -(d*u)*(-l)=d by rw [neg_mul_neg,mul_assoc,mul_comm u,hl,mul_one]]
  have hZ : Z.map π=J (ResidueField V) := by
    rw [show Z=C (-l)*A from rfl,Polynomial.map_mul,Polynomial.map_C,he,
      map_neg,map_neg,neg_mul_neg,← mul_assoc,← map_mul,← map_mul,hl,map_one,map_one,one_mul]
  rw [← hZ]
  exact scaled_tail c (neg_ne_zero.mpr c.ne) hz

end MF01.LastGate.ContactLift
