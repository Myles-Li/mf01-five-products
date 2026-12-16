import NLA.MF01.JetMatch7
import NLA.MF01.JetRow7_25
import NLA.MF01.SquareBounds7

/-! The four unused rows evaluated at the approximation, modulo Z^23. -/
open IsLocalRing
namespace MF01.Whole7.Jet
variable {R : Type*} [CommRing R]

structure Residual (z u : R) : Prop where
  nilpotent : z^23=0
  f : eval (pt z u) result_9=0
  g : eval (pt z u) result_19=0
  h : eval (pt z u) result_21=0
  k : eval (pt z u) result_25=0

lemma mk_residual (z u : R) (hz : z^23=0)
    (hp : Zeros ⟨scale*z,2*u,u^2+2,third z u,fourth z u⟩) :
    Residual z u := by
  refine ⟨hz,?_,?_,?_,?_⟩
  · rw [← at_9 u hz,hp.1]
  · rw [← at_19 u hz,hp.2.2.2.1]
  · rw [← at_21 u hz,hp.2.2.2.2.1]
  · rw [← at_25 u hz,hp.2.2.2.2.2]

def factor (w n h i j : ℕ) (f : Terms) : Expr (w+n) :=
  .mul (.leaf w [(⟨j,(w+i-j)/2,i,0,0⟩,7^h)]) (.leaf n f)

lemma factor_eval (z u : R) (w n h i j : ℕ) (f : Terms) :
    Expr.atPoint (pt z u) (factor w n h i j f) =
      eval (pt z u) f * 7^h * z^i * u^j := by
  rw [factor,Expr.atPoint,Expr.atPoint,Expr.atPoint]
  simp only [eval,val,pt,one_pow,mul_one,Int.cast_pow,Int.cast_ofNat,add_zero]
  ring

def multiple (n : ℕ) (v : ℤ) (f : Terms) : Expr n :=
  .mul (.leaf n f) (const v)

lemma multiple_eval (z u : R) (n : ℕ) (v : ℤ) (f : Terms) :
    Expr.atPoint (pt z u) (multiple n v f) = eval (pt z u) f * v := by
  simp [multiple,Expr.atPoint,const,eval,val]

variable [IsDomain R] [PreValuationRing R] [CharP (ResidueField R) 7]
local notation "π" => residue R

lemma residue_eval {z u : R} {j : ℤ} (hz : π z=0) (hu : π u=j) (f : Terms)
    (r : ℕ) (h : eval (pt (0:ℤ) j) f % 7 = (r:ℤ)) :
    π (eval (pt z u) f) = r := by
  let v := eval (pt (0:ℤ) j) f
  have he : (v:ResidueField R)=r := by
    have h1 := congrArg (Int.castRingHom (ResidueField R)) (Int.emod_add_mul_ediv v 7)
    have h7 : (7:ResidueField R)=0 := by exact_mod_cast CharP.cast_eq_zero (ResidueField R) 7
    rw [show v%7=(r:ℤ) from h,map_add,map_mul] at h1
    simpa only [Int.coe_castRingHom,Int.cast_natCast,Int.cast_ofNat,h7,zero_mul,add_zero] using h1.symm
  have h2 := map_pt (Int.castRingHom (ResidueField R)) 0 j f
  rw [map_pt,hz,hu]
  simp only [map_zero,Int.coe_castRingHom] at h2
  exact h2.symm.trans he

theorem residual_quotient (I : Ideal R) {z u x y : R}
    (hz : π z=0) (hu : π u=0 ∨ π u=2) (hx : π x=0) (hy : π y=0)
    (hp : Zeros (squarePt (scale*z) u x y))
    (hw : (Ideal.Quotient.mk I z)^23=0) :
    Residual (Ideal.Quotient.mk I z) (Ideal.Quotient.mk I u) := by
  have hm := matching I hz hu hx hy hp hw
  dsimp only at hm
  apply mk_residual _ _ hw
  have hh : Zeros (send (Ideal.Quotient.mk I) (squarePt (scale*z) u x y)) := by
    simp only [Zeros,value_send,hp.1,hp.2.1,hp.2.2.1,hp.2.2.2.1,hp.2.2.2.2.1,
      hp.2.2.2.2.2,map_zero,and_self]
  rw [map_sq,map_mul,map_intCast,squarePt,hm.1,hm.2] at hh
  exact hh

end MF01.Whole7.Jet
