import NLA.MF01.TwinsPlane

/-! Exact bivariate elimination. Neither the linearizing coefficient
nor the polynomial of degree six is assumed to split. -/
namespace MF01.LastGate.ContactLift.Ends.Twins
variable {F : Type*} [Field F] [CharP F 13] {x y : F}

def pivot (x : F) := 2*x^3+3*x^2+6*x+5
def offset (x : F) := -4*x^4-6*x^3-6*x^2+6*x-5
def sixth (x : F) := x^6+2*x^5-2*x^4+6*x^3+3*x^2+5*x+5
def recover (x : F) := 3*x^5-5*x^3-5*x^2+5*x+1

lemma linearize (hx : x≠0) (hu : planeU x y=0) (hv : planeV x y=0) :
    pivot x*y+offset x=0 := by
  apply mul_left_cancel₀ hx
  rw [pivot,offset]
  unfold planeU at hu
  unfold planeV at hv
  linear_combination -6*hv-(-2*x^2+6*x+5)*hu-
    (2*x^4+x^3*y+6*x^3+x^2*y+x^2)*(Outer.thirteen (R:=F))

lemma pivot_live (h : pivot x*y+offset x=0) : pivot x≠0 := by
  intro hp
  rw [hp,zero_mul,zero_add] at h
  have he : (1:F)=0 := by
    unfold pivot at hp
    unfold offset at h
    linear_combination (x^3-6*x^2-3*x+4)*hp+(-6*x^2-3*x-4)*h-
      (2*x^6+3*x^5+4*x^4-2*x^3+3)*(Outer.thirteen (R:=F))
  exact one_ne_zero he

lemma eliminant (hu : planeU x y=0) (h : pivot x*y+offset x=0) :
    6*(x-1)*(x+5)*sixth x=0 := by
  let p := pivot x
  let q := offset x
  have he : (-2*x^3-5*x^2+x)*p^2-(x^2-x)*p*q-6*q^2=0 := by
    unfold planeU at hu
    change p*y+q=0 at h
    linear_combination p^2*hu+(6*(p*y-q)-(x^2-x)*p)*h
  unfold p q pivot offset at he
  unfold sixth
  linear_combination he-(-10*x^8-32*x^7-59*x^6-35*x^5-53*x^4-11*x^3-52*x^2+30*x)*
    (Outer.thirteen (R:=F))

lemma exceptional (h : pivot x*y+offset x=0) (ht : planeT x y≠0) :
    x-1≠0 ∧ x+5≠0 := by
  have hp := Outer.thirteen (R:=F)
  constructor
  · intro hx
    have h1 := sub_eq_zero.mp hx
    subst x
    have hy : y=5 := by
      have hn : (3:F)≠0 := by
        exact_mod_cast (show ((3:ℕ):F)≠0 from fun hz => (by decide : ¬13∣3)
          ((CharP.cast_eq_zero_iff _ 13 3).mp hz))
      apply mul_left_cancel₀ hn
      rw [pivot,offset] at h
      linear_combination h-y*hp
    apply ht
    rw [hy,planeT];linear_combination -46*hp
  intro hx
  have h5 : x= -5 := by linear_combination hx
  subst x
  have hy : y=3 := by
    have hn : (5:F)≠0 := by
      exact_mod_cast (show ((5:ℕ):F)≠0 from fun hz => (by decide : ¬13∣5)
        ((CharP.cast_eq_zero_iff _ 13 5).mp hz))
    apply mul_left_cancel₀ hn
    rw [pivot,offset] at h
    linear_combination -h-(15*y+150)*hp
  apply ht
  rw [hy,planeT];linear_combination 278*hp

theorem solve_plane (hx : x≠0) (ht : planeT x y≠0) (hu : planeU x y=0) (hv : planeV x y=0) :
    sixth x=0 ∧ y=recover x := by
  have he := linearize hx hu hv
  have hp := pivot_live he
  obtain ⟨h1,h5⟩ := exceptional he ht
  have h6 : (6:F)≠0 := by
    exact_mod_cast (show ((6:ℕ):F)≠0 from fun hz => (by decide : ¬13∣6)
      ((CharP.cast_eq_zero_iff _ 13 6).mp hz))
  have hs := (mul_eq_zero.mp (eliminant hu he)).resolve_left
    (mul_ne_zero (mul_ne_zero h6 h1) h5)
  refine ⟨hs,?_⟩
  apply mul_left_cancel₀ hp
  unfold pivot offset at he
  unfold sixth at hs
  unfold pivot recover
  linear_combination he-(6*x^2-3*x)*hs-
    (2*x^6-4*x^5-3*x^4-5*x^3-x^2+4*x)*(Outer.thirteen (R:=F))

end MF01.LastGate.ContactLift.Ends.Twins
