import NLA.MF01.EndpointBase7

/-! The leading four equations determine the four coordinates modulo
any ideal, among lifts of the same base point with A fixed. -/
open IsLocalRing
namespace MF01.Whole7.PureChart
open Terms19 (Point)
open JetDifference (First)
variable {R : Type*} [CommRing R] [IsDomain R] [PreValuationRing R]
  [CharP (ResidueField R) 7]
local notation "π" => residue R
local notation "p₀" => send (Int.castRingHom (ResidueField R)) base

lemma derivative_trivial {x y : Point R} {d : R} (I : Ideal R)
    (hd : π d=0) (hn : d∉I) (v : Fin 4 → ResidueField R)
    (hh : Linear d x y ⟨v 0,0,v 1,v 2,v 3⟩)
    (hp : send π y=p₀) (hx : Eqs x)
    (hy : eval y E9∈I ∧ eval y E17∈I ∧ eval y E18∈I ∧ eval y E19∈I) : v=0 := by
  have eq (f : Terms) (he : eval x f=0) (hi : eval y f∈I) :=
    (diff_reduced hd hh hp f).zero_mod hn (by rw [he,zero_sub];exact I.neg_mem hi)
  obtain ⟨f,g,h,k,_⟩ := hx
  obtain ⟨a,b,c,e⟩ := hy
  have h9 := eq E9 f a
  have h17 := eq E17 g b
  have h18 := eq E18 h c
  have h19 := eq E19 k e
  rw [der9] at h9
  rw [der17] at h17
  rw [der18] at h18
  rw [der19] at h19
  simp only [dot,Int.cast_ofNat,Int.cast_zero,Int.cast_one,zero_mul,mul_zero,add_zero,
    zero_add,one_mul] at h9 h17 h18 h19
  have h5 : (5:ResidueField R)≠0 := by
    exact_mod_cast (show ((5:ℕ):ResidueField R)≠0 from fun h =>
      (by decide : ¬7 ∣ 5) ((CharP.cast_eq_zero_iff _ 7 _).mp h))
  have h0 := (mul_eq_zero.mp h19).resolve_left h5
  have h3 : v 3=0 := by linear_combination 2*h17-h9
  have h1 : v 1=0 := by linear_combination h17-3*h3
  have h2 : v 2=0 := by linear_combination h18-4*h0-h1-6*h3
  funext i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2
  · exact h3

lemma unique_endpoint (I : Ideal R) {x y : Point R} (ha : x.z=y.z)
    (hb : send π x=p₀) (hp : send π y=p₀) (hx : Eqs x)
    (hy : eval y E9∈I ∧ eval y E17∈I ∧ eval y E18∈I ∧ eval y E19∈I) :
    send (Ideal.Quotient.mk I) x=send (Ideal.Quotient.mk I) y := by
  let f : Fin 4 → R := ![x.y,x.w,x.a,x.b]
  let g : Fin 4 → R := ![y.y,y.w,y.a,y.b]
  have he (i : Fin 4) : π (f i)=π (g i) := by
    have he := hb.trans hp.symm
    simp only [send,Point.mk.injEq] at he
    fin_cases i
    · exact he.1
    · exact he.2.2.1
    · exact he.2.2.2.1
    · exact he.2.2.2.2
  have hall : ∀ i, f i-g i ∈ I := by
    by_contra! hn
    obtain ⟨d,v,hI,_,hd,⟨i,hi⟩,hv⟩ := JetDifference.direction I he hn
    have hl : Linear d x y ⟨v 0,0,v 1,v 2,v 3⟩ :=
      ⟨hv 0,by rw [ha];exact First.const d y.z,hv 1,hv 2,hv 3⟩
    rw [derivative_trivial I hd hI v hl hp hx hy] at hi
    exact zero_ne_one hi
  rw [send,send,Point.mk.injEq]
  exact ⟨Ideal.Quotient.eq.mpr (hall 0),congrArg _ ha,Ideal.Quotient.eq.mpr (hall 1),
    Ideal.Quotient.eq.mpr (hall 2),Ideal.Quotient.eq.mpr (hall 3)⟩

end MF01.Whole7.PureChart
