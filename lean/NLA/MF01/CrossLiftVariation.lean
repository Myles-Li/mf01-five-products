import NLA.MF01.CrossLiftDiffPoly

open Polynomial
namespace MF01.LastGate.CrossLift
variable {R F : Type*} [CommRing R] [Field F] {ρ : R →+* F} {σ : R →+* R}
  {z g f : R} {H A M B : R[X]}

structure Variation (d : Diff ρ σ) (z g f : R) (H A M B : R[X])
    (dz dg df : F) (dH dA dM dB : F[X]) : Prop where
  z' : d.has z dz
  g' : d.has g dg
  f' : d.has f df
  H' : d.poly H dH
  A' : d.poly A dA
  M' : d.poly M dM
  B' : d.poly B dB
  tangent : dz=0 → dg=0 → df=0 → dH=0 → dA=0 → dM=0 → dB=0 → False

noncomputable def collect (P : R[X]) (n : ℕ) := (List.range n).map P.coeff

lemma member {P : R[X]} {i n : ℕ} (hi : i<n) : P.coeff i ∈ collect P n :=
  List.mem_map.mpr ⟨i,List.mem_range.mpr hi,rfl⟩

lemma collect_all {P : R[X]} {n : ℕ} {s : R → Prop} (h : ∀ i, s (P.coeff i)) :
    ∀ x ∈ collect P n, s x := by
  intro x hx
  obtain ⟨i,-,rfl⟩ := List.mem_map.mp hx
  exact h i

lemma collect_fix {P : R[X]} {n : ℕ} (he : (P.map σ).map ρ=P.map ρ) :
    ∀ x ∈ collect P n, ρ (σ x)=ρ x := by
  apply collect_all
  intro i
  rw [← coeff_map,← coeff_map,he,coeff_map]

lemma collect_zero {d : Diff ρ σ} {P : R[X]} {n : ℕ} (he : d.poly P 0) :
    ∀ x ∈ collect P n, d.has x 0 := by
  apply collect_all
  intro i
  simpa only [coeff_zero] using he i

lemma Point.variation (h : Point ρ z g f H A M B) (m : Mate ρ σ z g f H A M B)
    (hρ : Chain ρ) :
    ∃ (d : Diff ρ σ), ∃ dz dg df dH dA dM dB, Variation d z g f H A M B dz dg df dH dA dM dB := by
  let l := z::g::f::(collect H 4 ++ collect A 13 ++ collect M 7 ++ collect B 9)
  let sub := fun x : R => x-σ x
  have hm : sub g ∈ l.map sub := List.mem_map_of_mem (by simp [l])
  obtain ⟨δ,ht,hd⟩ := hρ.least _ hm
  have hn : δ≠0 := by
    intro he
    have hh := hd _ hm
    rw [he,zero_dvd_iff,show sub g=g by simp [sub,m.null]] at hh
    exact h.nz hh
  obtain ⟨x,hx,hδ⟩ := List.mem_map.mp ht
  have he : ∀ x ∈ l, ρ (σ x)=ρ x := by
    simp only [l,List.forall_mem_cons,List.forall_mem_append]
    exact ⟨m.zfix,by rw [m.null,map_zero,h.bar],m.ffix,
      ⟨⟨collect_fix m.Hfix,collect_fix m.Afix⟩,collect_fix m.Mfix⟩,collect_fix m.Bfix⟩
  let d : Diff ρ σ := ⟨δ,hρ,hn,by rw [← hδ,show sub _=_ from rfl,map_sub,he x hx,sub_self]⟩
  have dd : ∀ y ∈ l, d.δ∣y-σ y := fun y hy => hd _ (List.mem_map_of_mem hy)
  simp only [l,List.forall_mem_cons,List.forall_mem_append] at dd
  obtain ⟨⟨uz,hz⟩,⟨ug,hg⟩,⟨uf,hf⟩,⟨⟨hH,hA⟩,hM⟩,hB⟩ := dd
  obtain ⟨dH,hdH⟩ := d.choose_poly H 4 (Nat.lt_succ_of_le h.degH) (fun i hi => hH _ (member hi))
  obtain ⟨dA,hdA⟩ := d.choose_poly A 13 (Nat.lt_succ_of_le h.degA) (fun i hi => hA _ (member hi))
  obtain ⟨dM,hdM⟩ := d.choose_poly M 7 (Nat.lt_succ_of_le h.degM) (fun i hi => hM _ (member hi))
  obtain ⟨dB,hdB⟩ := d.choose_poly B 9 (Nat.lt_succ_of_le h.degB) (fun i hi => hB _ (member hi))
  refine ⟨d,ρ uz,ρ ug,ρ uf,dH,dA,dM,dB,⟨uz,hz,rfl⟩,⟨ug,hg,rfl⟩,⟨uf,hf,rfl⟩,
    hdH,hdA,hdM,hdB,?_⟩
  rintro ez eg ef rfl rfl rfl rfl
  have hs : ∀ y ∈ l, d.has y 0 := by
    simp only [l,List.forall_mem_cons,List.forall_mem_append]
    exact ⟨⟨_,hz,ez⟩,⟨_,hg,eg⟩,⟨_,hf,ef⟩,
      ⟨⟨collect_zero hdH,collect_zero hdA⟩,collect_zero hdM⟩,collect_zero hdB⟩
  have hu : d.has x 1 := ⟨1,by rw [mul_one];exact hδ,map_one ρ⟩
  exact zero_ne_one ((hs x hx).unique hu)

end MF01.LastGate.CrossLift
