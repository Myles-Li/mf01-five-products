import NLA.MF01.OrdinaryLift

/-! Lifting a residue factor through a valuation subring of an algebraically
closed field does not require any Henselian approximation argument. -/

open Polynomial
namespace MF01.Hermite19

variable {V : ValuationSubring K} {F : Type*} [Field F] (π : V →+* F)

lemma split_local {M : V[X]} (hm : M.Monic) : M.Splits := by
  classical
  let f := algebraMap V K
  have hf : Function.Injective f := IsFractionRing.injective V K
  have hi (x : K) (hx : x ∈ (M.map f).roots) : x ∈ f.range := by
    have hh : IsIntegral V x := by
      refine ⟨M,hm,?_⟩
      rw [← eval_map]
      exact isRoot_of_mem_roots hx
    exact (isIntegrallyClosed_iff K).mp (inferInstance : IsIntegrallyClosed V) hh
  have hs := filter_roots_map_range_eq_map_roots hf M
  rw [Multiset.filter_eq_self.mpr hi] at hs
  have hc := congrArg Multiset.card hs
  rw [Multiset.card_map,← (IsAlgClosed.splits _).natDegree_eq_card_roots,
    natDegree_map_eq_of_injective hf] at hc
  exact splits_iff_card_roots.mpr hc.symm

lemma peel_root {M : V[X]} {N : F[X]} {a : F} (hm : M.Monic)
    (he : M.map π = (X-C a)*N) :
    ∃ v : V, ∃ L : V[X], π v = a ∧ M = (X-C v)*L ∧ L.Monic ∧ L.map π = N := by
  have hne : M.map π ≠ 0 := (hm.map π).ne_zero
  have hr : a ∈ (M.map π).roots :=
    (mem_roots hne).mpr (by rw [he];simp [IsRoot])
  rw [(split_local hm).roots_map_of_ne_zero hne] at hr
  obtain ⟨v,hv,hπ⟩ := Multiset.mem_map.mp hr
  obtain ⟨L,hl⟩ := dvd_iff_isRoot.mpr (isRoot_of_mem_roots hv)
  refine ⟨v,L,hπ,hl,(monic_X_sub_C v).of_mul_monic_left (by rwa [← hl]),?_⟩
  rw [hl,Polynomial.map_mul,Polynomial.map_sub,Polynomial.map_X,Polynomial.map_C,hπ] at he
  exact mul_left_cancel₀ (X_sub_C_ne_zero _) he

lemma peel_pair {M : V[X]} {c : F} (hm : M.Monic)
    (he : M.map π = (X-C c)^2) (hu : IsUnit (2:V)) (h2 : (2:F) ≠ 0) :
    ∃ t δ : V, π t = c ∧ π δ = 0 ∧ M = (X-C t)^2+C δ := by
  rw [sq] at he
  obtain ⟨u,L,hu',hM,hl,hL⟩ := peel_root π hm he
  rw [← mul_one (X-C c)] at hL
  obtain ⟨v,R,hv,hL',hr,hR⟩ := peel_root π hl hL
  have hone : R = 1 := by
    have hd := hr.natDegree_map π
    rw [hR,natDegree_one] at hd
    have h0 : R.coeff 0 = 1 := by rw [hd,coeff_natDegree,hr.leadingCoeff]
    exact (eq_C_of_natDegree_le_zero hd.symm.le).trans (by rw [h0,map_one])
  obtain ⟨t,ht⟩ := (hu.dvd : (2:V) ∣ u+v)
  have hc : π t = c := by
    apply mul_left_cancel₀ h2
    rw [← map_ofNat π 2,← map_mul,← ht,map_add,hu',hv,map_ofNat,two_mul]
  refine ⟨t,u*v-t^2,hc,by rw [map_sub,map_mul,map_pow,hu',hv,hc,sq,sub_self],?_⟩
  rw [hM,hL',hone,mul_one,map_sub,map_mul,map_pow]
  have ha := congrArg (C : V →+* V[X]) ht
  rw [map_add,map_mul,map_ofNat] at ha
  linear_combination -X*ha

variable [CharP F 19]

theorem lift_ordinary_quartic {M : V[X]} {c : F} (hm : M.Monic)
    (he : M.map π = X*(X-1)*(X-C c)^2) (hu : IsUnit (2:V)) :
    ∃ r s t δ : V, π r = 0 ∧ π s = 0 ∧ π t = c ∧ π δ = 0 ∧
      M = (X+C (4*r))*((X-1)+C (4*s))*((X-C t)^2+C δ) := by
  have h2 : (2:F) ≠ 0 := by exact_mod_cast (cast19_ne (F:=F) 2 (by decide))
  have h4 : (4:F) ≠ 0 := by exact_mod_cast (cast19_ne (F:=F) 4 (by decide))
  have hu4 : IsUnit (4:V) := by rw [show (4:V)=(2:V)^2 by norm_num];exact hu.pow 2
  have he' : M.map π = (X-C 0)*((X-C 1)*(X-C c)^2) := by
    rw [he,map_zero,map_one,sub_zero,mul_assoc]
  obtain ⟨u,N,hu',hM,hn,hN⟩ := peel_root π hm he'
  obtain ⟨v,L,hv,hN',hl,hL⟩ := peel_root π hn hN
  obtain ⟨t,δ,ht,hδ,hL'⟩ := peel_pair π hl hL hu h2
  obtain ⟨r,hr⟩ := (hu4.dvd : (4:V) ∣ -u)
  obtain ⟨s,hs⟩ := (hu4.dvd : (4:V) ∣ 1-v)
  have hr' : π r = 0 := by
    apply (mul_eq_zero.mp (show (4:F)*π r=0 from ?_)).resolve_left h4
    rw [← map_ofNat π 4,← map_mul,← hr,map_neg,hu',neg_zero]
  have hs' : π s = 0 := by
    apply (mul_eq_zero.mp (show (4:F)*π s=0 from ?_)).resolve_left h4
    rw [← map_ofNat π 4,← map_mul,← hs,map_sub,map_one,hv,sub_self]
  refine ⟨r,s,t,δ,hr',hs',ht,hδ,?_⟩
  rw [hM,hN',hL',← hr,← hs,map_neg,map_sub,map_one]
  ring

end MF01.Hermite19
