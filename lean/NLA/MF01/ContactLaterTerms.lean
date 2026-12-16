import NLA.MF01.ContactIdeal
import NLA.MF01.ContactRefined7
import NLA.MF01.ContactRefined8
import NLA.MF01.ContactPairPack

/-! Keep the leading thirteenth terms exactly, including their
linear and cubic factors. Divide the rest by the second scale. -/
open Polynomial IsLocalRing
namespace MF01.LastGate.ContactLift.Pair
open Local
variable {V : ValuationSubring AlgClosureReal} [CharP (ResidueField V) 13]
local notation "π" => residue V
variable {a b w v δ l₁ l₂ f g h : V}

omit [CharP (ResidueField V) 13] in
lemma low_x (ha : π a=0) (hl : Z7 a (a^2*w)=l₁)
    (hf : F7 a (a^2*w)=δ*f) (hg : G7 a (a^2*w)=δ*g)
    (hd : δ∣13*a^9) (hw : δ∣a^9*w) :
    ∃ L : V[X], rx a w^2=qx a w+C l₁*ax a+C δ*L ∧
      L.map π=C (π f)*X^6+C (π g)*X^5 := by
  obtain ⟨u,hu⟩ := hd
  obtain ⟨k,hk⟩ := hw
  refine ⟨C f*X^6+C g*X^5+C a*(C u*err7 a w+C k*alt7 a w),?_,?_⟩
  · rw [rx,qx,ax,sub_eq_iff_eq_add.mp (sq7 a (a^2*w)),refine7,hl,hf,hg,
      hu,pow_one,hk]
    simp only [map_mul]
    ring
  simp [ha]

omit [CharP (ResidueField V) 13] in
lemma low_y (hb : π b=0) (hl : Z8 b (b^2*v)=l₂)
    (hf : F8 b (b^2*v)=δ*h) (hd : δ∣13*b^9) (hv : δ∣b^9*v^2) :
    ∃ M : V[X], ry b v^2=qy b v+C l₂*ay b v+C δ*M ∧
      M.map π=C (π h)*(X-1)^7 := by
  obtain ⟨u,hu⟩ := hd
  obtain ⟨k,hk⟩ := hv
  let W := C h*X^7+C b*(C u*err8 b v+C k*alt8 b v)
  have he : root8 b (b^2*v)^2=Local.block 7 b (b^2*v)+
      C l₂*(X*(X^2+C (4*b)*X+C (4*(b^2*v))))+C δ*W := by
    rw [sub_eq_iff_eq_add.mp (sq8 b (b^2*v)),refine8,hl,hf,hu,hk]
    unfold W
    simp only [map_mul]
    ring
  refine ⟨taylor (-1) W,?_,?_⟩
  · rw [ry,qy,ay,← taylor_pow,he]
    simp only [map_add,taylor_mul,taylor_C]
  have hW : W.map π=C (π h)*X^7 := by simp [W,hb]
  rw [map_taylor,hW,taylor_mul,taylor_C,taylor_pow,taylor_X,map_neg,map_neg,map_one,map_one,
    ← sub_eq_add_neg]

end MF01.LastGate.ContactLift.Pair
