import NLA.MF01.TwinsCubic

/-! A cubic with vanishing discriminant over the residue field
can be written with its double root parameter in that very field. -/
open Polynomial
namespace MF01.LastGate.ContactLift.Ends.Twins
open CrossLift
variable {F : Type*} [Field F] [CharP F 13] {a b c r : F} {P U : F[X]} {j : F}

lemma cubic_shape (hm : delta a b=r^2) (hl : line a b c=r^3) :
    ∃ u v, rev3 a b c=(1+C u*X)^2*(1+C v*X) ∧ v-u=r := by
  let u := 9*(a-r)
  let v := 9*(a+2*r)
  have hz := Outer.thirteen (R:=F)
  have hd : v-u=r := by unfold u v;linear_combination 2*r*hz
  have h1 : a=2*u+v := by unfold u v;linear_combination -2*a*hz
  have h2 : b=u^2+2*u*v := by
    unfold delta at hm
    unfold u v
    linear_combination -243*hm-56*b*hz
  have h3 : c=u^2*v := by
    unfold delta at hm
    unfold line at hl
    unfold u v
    linear_combination -2187*a*hm+1458*hl+(-729*a*b-785*c)*hz
  refine ⟨u,v,?_,hd⟩
  have ha := congrArg (C : F →+* F[X]) h1
  have hb := congrArg (C : F →+* F[X]) h2
  have hc := congrArg (C : F →+* F[X]) h3
  simp only [map_add,map_mul,map_pow,map_ofNat] at ha hb hc
  rw [rev3,ha,hb,hc];ring

theorem Flat.third (h : Flat a b c 0) (hr : Read P U (four a b c 0) 0 j) :
    ∃ u v, four a b c 0=(1+C u*X)^2*(1+C v*X) ∧ j=3*(v-u)^5 := by
  obtain ⟨r,hm,hl⟩ := parameters h.cubic
  obtain ⟨u,v,he,hd⟩ := cubic_shape hm hl
  have hD : four a b c 0=rev3 a b c := by simp [four,two,rev3]
  refine ⟨u,v,hD.trans he,?_⟩
  rw [hr.low,hD,fifth_cubic,hm,hl,hd];ring

end MF01.LastGate.ContactLift.Ends.Twins
