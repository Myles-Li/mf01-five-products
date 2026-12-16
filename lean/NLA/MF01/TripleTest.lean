import NLA.MF01.TripleCuts

/-! Over all possible relative scales, the fifth projection is
either nonzero on the distinguished line or the normalized
fourth coefficient cancels. -/
open Polynomial IsLocalRing
namespace MF01.LastGate.ContactLift.Ends.Triple
variable {F : Type*} [Field F] {Z B : F[X]} {u : F}

lemma shape (hd : Z.natDegree≤6) (hx : X^3∣Z) (hy : (X-1)^4∣Z+C u) :
    Z=C u*(X^3*v F) := by
  have hm := y_monic F
  apply Outer.agree ((monic_X.pow 3).mul (hm.pow 4)) _ hd
  · unfold v;compute_degree
  · apply coprime01.pow.mul_dvd
    · exact dvd_sub hx (dvd_mul_of_dvd_right (dvd_mul_right _ _) _)
    have hh : (X-1)^4∣C u*(X^3*v F)+C u :=
      ⟨C u*(1+4*X+10*X^2),by unfold v;ring⟩
    convert dvd_sub hy hh using 1;ring
  rw [(monic_X.pow 3).natDegree_mul (hm.pow 4),natDegree_X_pow,deg_right]
  decide

lemma shape_axis [CharP F 13] (hb : B=oct F)
    (hz : Z=C u*(X^3*v F)) (hu : u≠0) :
    axis B Z ∧ project B Z .fifth≠0 := by
  have hd : Z.natDegree≤6 := by rw [hz];unfold v;compute_degree
  have he : rem8 B Z=C u*(X^3*v F) := by
    rw [rem8,coeff_eq_zero_of_natDegree_lt (hd.trans_lt (by decide : 6<8)),map_zero,
      zero_mul,sub_zero,hz]
  have hp := Outer.thirteen (R:=F)
  have h7 := (oct_coeff hb).2.1
  have hr : project B Z .sixth=10*u ∧ project B Z .fifth=3*u ∧ project B Z .skew=3*u := by
    simp only [project,he,h7,coeff_C_mul,coeff_X_pow_mul _ 3 3,coeff_X_pow_mul _ 3 2,
      coeff_X_pow_mul _ 3 1,coeff_X_pow_mul _ 3 0,v,coeff_add,coeff_sub,
      coeff_neg,coeff_mul_X]
    norm_num
    refine ⟨by ring,?_,?_⟩
    · linear_combination -3*u*hp
    linear_combination 14*u*hp
  rw [axis,hr.1,hr.2.1,hr.2.2]
  have h3 : (3:F)≠0 := by
    exact_mod_cast (show ((3:ℕ):F)≠0 from fun h => (by decide : ¬13∣3)
      ((CharP.cast_eq_zero_iff F 13 3).mp h))
  exact ⟨⟨by linear_combination u*hp,rfl⟩,mul_ne_zero h3 hu⟩

variable {V : ValuationSubring AlgClosureReal} [CharP (ResidueField V) 13]
variable {c : IntegralUnit V 12 14} {f : Frame c} {g : Block f} {r : Roots g} {z : Chart r}
local notation "π" => residue V

theorem Layer.test (h : Layer z) (hj : (X-1)^2∣f.J.map π) : h.target.eval 1=0 := by
  obtain ⟨p,a,w,b₁,b₂,b₃,Z,hp,hq,hu,h1,h2,h3,hZ,hn⟩ :=
    Pair.next_scale f.F f.u 0 0 0 h.live
  obtain ⟨hx,hy⟩ := h.normalize hp hq hu hZ
  have hd := f.degreeF
  rw [hZ,natDegree_C_mul hp] at hd
  have hz : Z.map π=C (π w)*(X^3*v (ResidueField V)) := by
    apply shape (natDegree_map_le.trans hd) hx
    have hc : (X-1)^4∣C (π a)*((X-1)^4*h.target) :=
      dvd_mul_of_dvd_right (dvd_mul_right _ _) _
    exact (dvd_sub_left hc).mp ((pow_dvd_pow _ (by decide : 4≤5)).trans hy)
  have hw : π w=0 := by
    by_contra hw
    have ho : c.reduce.B=oct (ResidueField V) := f.octic
    obtain ⟨ha,hv⟩ := shape_axis ho hz hw
    obtain ⟨k,hk,hk0⟩ := h.gain
    have hb : f.b=p^2*(a^2*k) := by rw [hk,hq,mul_pow,mul_assoc]
    have he (i) : project c.B f.E i=p*project c.B Z i := by
      rw [f.projectF,hZ,Quarter.project_scale]
    exact (f.later p _ Z hb (by rw [map_mul,hk0,mul_zero]) he ha hv).2 hj
  rw [hw,map_zero,zero_mul] at hz
  have kill (x : V) (he : (0:V)=p*x) : π x=0 :=
    by rw [(mul_eq_zero.mp he.symm).resolve_left hp,map_zero]
  have ha : π a≠0 := by simpa [kill _ h1,kill _ h2,kill _ h3,hz,hw] using hn
  rw [hz,hw,map_zero,add_zero,zero_sub,dvd_neg,mul_left_comm,
    show (5:ℕ)=4+1 by decide,pow_add,pow_one,mul_dvd_mul_iff_left (pow_ne_zero 4 one_ne_X),
    ← map_one (C : ResidueField V →+* (ResidueField V)[X]),dvd_iff_isRoot,IsRoot,
    eval_mul,eval_C] at hy
  exact (mul_eq_zero.mp hy).resolve_left ha

end MF01.LastGate.ContactLift.Ends.Triple
