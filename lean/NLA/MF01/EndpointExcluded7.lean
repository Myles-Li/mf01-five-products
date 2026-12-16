import NLA.MF01.SquareExcluded7
import NLA.MF01.EndpointUnique7

/-! The fifth row detects r^21, forcing Q to be a multiple of 7,
whereas Q*T^2=7 and T lies in the maximal ideal. -/
open IsLocalRing
namespace MF01.Whole7.PureChart
open Terms19 (Point)
open Hermite19 (K)
open Uni

lemma map_specialize {R S : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) (r : R) : send φ (specialize approx r)=specialize approx (φ r) := by
  simp only [specialize,send,← eval_send,pt,map_one,map_pow]

lemma approx_zero {R : Type*} [CommRing R] :
    specialize approx (0:R)=send (Int.castRingHom R) base := by
  simp [approx,specialize,eval,val,pt,send,base]

variable {V : ValuationSubring K} [CharP (ResidueField V) 7]
local notation "π" => residue V

lemma detect {t a b c q r : V} (ht : π t=0) (ha : π a=3) (hr : r=a-3)
    (he : Eqs ⟨t,a,b,c,q⟩) (d : V) (hd : d∣7) (hrd : d∣r^22) :
    d∣r^21 ∧ d∣q := by
  let I := Ideal.span ({d} : Set V)
  let φ := Ideal.Quotient.mk I
  let x : Point V := ⟨t,a,b,c,q⟩
  let y := specialize approx r
  have zero (u : V) : φ u=0 ↔ d∣u := by
    rw [show φ=Ideal.Quotient.mk I from rfl,Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.mem_span_singleton
  obtain ⟨hb,hc,hq⟩ := recover ht ha he
  have hx : send π x=send (Int.castRingHom (ResidueField V)) base := by
    simp [x,send,base,ht,ha,hb,hc,hq]
  have hy : send π y=send (Int.castRingHom (ResidueField V)) base := by
    rw [show y=specialize approx r from rfl,map_specialize,hr,map_sub,map_ofNat,ha,
      sub_self,approx_zero]
  have hxy : x.z=y.z := by
    change a=(specialize approx r).z
    rw [approx_a,hr,add_sub_cancel]
  have h7 : (7:V ⧸ I)=0 := by rw [← map_ofNat φ 7]; exact (zero _).mpr hd
  have h22 : (φ r)^22=0 := by rw [← map_pow];exact (zero _).mpr hrd
  have hn := approximation h7 h22
  have lift (f : Terms) (hf : eval (specialize approx (φ r)) f=0) : eval y f∈I := by
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    change φ (eval (specialize approx r) f)=0
    rw [← eval_send,map_specialize,hf]
  have hsame : send φ x=send φ y := unique_endpoint I hxy hx hy he
    ⟨lift E9 hn.1,lift E17 hn.2.1,lift E18 hn.2.2.1,lift E19 hn.2.2.2.1⟩
  have h5 : (φ r)^21=0 := by
    rw [← hn.2.2.2.2,← map_specialize]
    change eval (send φ y) E21=0
    rw [← hsame,eval_send,show eval x E21=0 from he.2.2.2.2.1,map_zero]
  refine ⟨(zero _).mp (by rw [map_pow,h5]),(zero _).mp ?_⟩
  have ha' := congrArg Point.b hsame
  change φ q=φ (specialize approx r).b at ha'
  rw [ha',approx_q,map_mul,map_pow,h5,mul_zero]

theorem no_endpoint : ¬ZCase V := by
  intro h
  obtain ⟨t,a,b,c,q,ht,ha,hq,he⟩ := recenter h
  let r := a-3
  have hr : π r=0 := by rw [show r=a-3 from rfl,map_sub,map_ofNat,ha,sub_self]
  have h7 : (7:V)≠0 := by norm_num
  rcases (PreValuationRing.iff_dvd_total.mp (inferInstance : PreValuationRing V)).total
      (7:V) (r^22) with h|h
  · obtain ⟨v,hv⟩ := (detect ht ha (r:=r) rfl he 7 (dvd_refl _) h).2
    have heq : v*t^2=1 := mul_left_cancel₀ h7 (by rw [← mul_assoc,← hv,hq,mul_one])
    have hu := congrArg π heq
    simp [ht] at hu
  · have hn : r≠0 := by
      intro hz
      rw [hz,zero_pow (by decide : 22≠0),zero_dvd_iff] at h
      exact h7 h
    obtain ⟨v,hv⟩ := (detect ht ha (r:=r) rfl he (r^22) h (dvd_refl _)).1
    have heq : r*v=1 := mul_left_cancel₀ (pow_ne_zero 21 hn)
      (by rw [← mul_assoc,← pow_succ,mul_one];exact hv.symm)
    have hu := congrArg π heq
    simp [hr] at hu

theorem only_sigma (h : Candidate 8 21) :
    ∃ U : ValuationSubring K, CharP (ResidueField U) 7 ∧ SCase U := by
  obtain ⟨U,h7,hp⟩ := only_pure h
  exact ⟨U,h7,(split hp).resolve_left no_endpoint⟩

end MF01.Whole7.PureChart
