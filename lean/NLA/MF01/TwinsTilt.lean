import NLA.MF01.TwinsBaseRows

/-! Only the cubic of the quadratic basis element and the two
odd terms survive in the three rows. -/
open Polynomial IsLocalRing
namespace MF01.LastGate.ContactLift.Ends.Twins
open Zoom
variable {R : Type*} [CommRing R]


variable {B I : R[X]} {h b e d l m : R}

lemma pr_decompose (hb : B.coeff 7=4*l)
    (hi : I=C h*quadBase l m^2+C b*quadBase l m+C e*X+C d) (i : Row) :
    project B (I^2-C (h^2)*quadBase l m^4) i=
      2*h*b*project B (quadBase l m^3) i+
      2*h*e*project B (X*quadBase l m^2) i+2*b*e*project B (X*quadBase l m) i := by
  let L := C (2*b*d)*quadBase l m+(C e*X+C d)^2
  have hd : L.natDegree≤2 := by unfold L quadBase;compute_degree
  have he : I^2-C (h^2)*quadBase l m^4=
      C (2*h*b)*quadBase l m^3+C (2*h*e)*(X*quadBase l m^2)+C (2*b*e)*(X*quadBase l m)+
      C (b^2+2*h*d)*quadBase l m^2+L := by
    rw [hi];unfold L
    simp only [map_ofNat,map_pow,map_mul,map_add];ring
  rw [he]
  simp only [pr_add,Quarter.project_scale,pr_low hd,pr_square hb,mul_zero,add_zero]

lemma base_rows (hb : B.coeff 7=4*l)
    (hi : I=C h*quadBase l m^2+C b*quadBase l m+C e*X+C d) :
    let L := project B (I^2-C (h^2)*quadBase l m^4)
    L .sixth=2*h*b ∧ L .fifth-3*l*L .sixth=2*h*e ∧
    L .skew+10*l^3*L .sixth=2*e*((4*m-6*l^2)*h+2*b) := by
  obtain ⟨a1,a2,a3⟩ := pr_cube hb m
  obtain ⟨b1,b2,b3⟩ := pr_x_square hb m
  obtain ⟨c1,c2,c3⟩ := pr_x B l m
  simp only [pr_decompose hb hi,a1,a2,a3,b1,b2,b3,c1,c2,c3]
  refine ⟨?_,?_,?_⟩ <;> ring

noncomputable def tilt (l : R) (x : Row → R) : Row → R
  | .sixth => x .sixth
  | .fifth => x .fifth-3*l*x .sixth
  | .skew => x .skew+10*l^3*x .sixth

lemma tilt_add {x y z : Row → R} {a b : R}
    (he : ∀ i, z i=a*x i+b*y i) (l : R) (i : Row) :
    tilt l z i=a*tilt l x i+b*tilt l y i := by
  cases i <;> simp only [tilt,he] <;> ring

end MF01.LastGate.ContactLift.Ends.Twins
