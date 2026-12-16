import NLA.MF01.TwinsExpand

/-! Read the small affine part by using both values and the
first derivative at zero. There is no lower bound on the top term. -/
open Polynomial IsLocalRing
namespace MF01.LastGate.ContactLift.Ends.Twins
open Zoom
variable {R : Type*} [CommRing R]


variable {I : R[X]} {l m h b e d : R}

lemma base_values (he : I=C h*quadBase l m^2+C b*quadBase l m+C e*X+C d) :
    I.coeff 0=h*m^2+b*m+d ∧ I.coeff 1=2*h*l*m+b*l+e ∧
    (taylor 1 I).coeff 0=h*(1+l+m)^2+b*(1+l+m)+e+d := by
  obtain ⟨_,hl,hm⟩ := quad_top l m
  have h1 : (quadBase l m^2).coeff 1=2*l*m := by
    rw [sq,coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => (quadBase l m).coeff i*(quadBase l m).coeff j)]
    norm_num [Finset.sum_range_succ,hm,hl];ring
  have h0 : (quadBase l m^2).coeff 0=m^2 := by
    rw [coeff_zero_eq_eval_zero,eval_pow,← coeff_zero_eq_eval_zero,hm]
  rw [he]
  refine ⟨?_,?_,?_⟩
  · simp only [coeff_add,coeff_C_mul,coeff_X,coeff_C,h0,hm];norm_num
  · simp only [coeff_add,coeff_C_mul,coeff_X,coeff_C,h1,hl];norm_num;ring
  rw [taylor_coeff_zero];simp [quadBase]

variable {V : ValuationSubring AlgClosureReal}
local notation "π" => residue V

lemma low_affine {I : V[X]} {h t l m b e d x y u : V}
    (hx : I.coeff 0=t^2*x) (hy : I.coeff 1=t*y) (hu : (taylor 1 I).coeff 0=t^2*u)
    (ht : π t=0) (hh : π h=0) (hy0 : π y=0) (hu0 : π u=0)
    (hl : ∃ a, l= -1+t*a) (hm : ∃ a, m=t*a)
    (he : I=C h*quadBase l m^2+C b*quadBase l m+C e*X+C d) :
    ∃ β γ δ : V, b=t*β ∧ π β=0 ∧ e=t^2*γ ∧ π γ= -π x ∧ d=t^2*δ ∧ π δ=π x := by
  obtain ⟨a,rfl⟩ := hl
  obtain ⟨k,rfl⟩ := hm
  obtain ⟨h0,h1,h2⟩ := base_values he
  rw [hx] at h0
  rw [hy] at h1
  rw [hu] at h2
  let β := 2*h*(-1+t*a)*k+t*(u-x)-t*h*((a+k)^2-k^2)-y
  have hb : b=t*β := by
    unfold β;linear_combination h1-h2+h0
  have hb0 : π β=0 := by simp [β,hh,ht,hy0]
  refine ⟨β,u-x-h*((a+k)^2-k^2)-β*a,x-h*k^2-β*k,hb,hb0,?_,?_,?_,?_⟩
  · linear_combination h0-h2-t*a*hb
  · simp [hu0,hh,hb0]
  · linear_combination -h0-t*k*hb
  simp [hh,hb0]

end MF01.LastGate.ContactLift.Ends.Twins
