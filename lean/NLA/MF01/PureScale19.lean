import NLA.MF01.PureShift19

/-! Choose a common divisor of seven weighted roots. This needs no
    discreteness or rank hypothesis. -/

open Polynomial IsLocalRing
namespace MF01.Hermite19.Pure
open Cubic19 Truncated19

variable {R F : Type*} [CommRing R] [IsDomain R] [Field F]

structure Data (s : Scale R F) (z a : R) (m : R[X]) where
  x : R
  y : R
  r : R
  q : R
  A : R
  U : R
  D : R
  nz : z ≠ 0
  rz : s.π z=0
  rel : a*z^8*3985034625=19*s.β
  degree : m.natDegree=4
  top : m.coeff 4=1
  first : m.coeff 3=s.t*x
  second : m.coeff 2=s.t^2*y
  third : m.coeff 1=s.t^3*r
  last : m.coeff 0=s.t^4*q
  ha : a=s.t^5*A
  hu : a*z^7=s.t^12*U
  hd : (2*z)^19=s.t^6*s.β*D
  nonzero : s.π x≠0 ∨ s.π y≠0 ∨ s.π r≠0 ∨ s.π q≠0 ∨ s.π A≠0 ∨ s.π U≠0 ∨ s.π D≠0

variable {V : ValuationSubring K}
local notation "π" => residue V

lemma nz_quotient {t x : V} {n : ℕ} (ht : t≠0) (h : t=t*x) :
    π (x^n) ≠ 0 := by
  have he : x=1 := mul_left_cancel₀ ht (h.symm.trans (mul_one t).symm)
  simp [he]

lemma root_zero {x y : V} {n : ℕ} (h : x^n=y) (hy : π y=0) : π x=0 := by
  rw [← h,map_pow] at hy
  exact eq_zero_of_pow_eq_zero hy

variable [CharP (ResidueField V) 19]

theorem choose (d : CollisionInput V) (hp : d.m.map π=X^4) :
    ∃ s : Scale V (ResidueField V), s.π=π ∧ s.β=d.b*3985034625 ∧
      Nonempty (Data s d.z d.a (taylor (-d.z) d.m)) := by
  obtain ⟨ha,hb⟩ := d.pure hp
  let β := d.b*3985034625
  have ub : IsUnit β := by
    apply unit_of_residue
    rw [show β=d.b*3985034625 from rfl,map_mul,map_ofNat,show (3985034625:ResidueField V)=9 by
      exact_mod_cast CharP.natCast_eq_natCast' (ResidueField V) 19 (a:=3985034625) (b:=9) (by decide)]
    exact mul_ne_zero hb (by exact_mod_cast cast19_ne (F:=ResidueField V) 9 (by decide))
  obtain ⟨δ,hδ⟩ := (ub.dvd : β ∣ (2*d.z)^19)
  have nd : δ ≠ 0 := by
    intro he
    rw [he,mul_zero] at hδ
    exact pow_ne_zero _ (mul_ne_zero (two_unit V).ne_zero d.distance) hδ
  have rd : π δ=0 := by
    have hz := congrArg π hδ.symm
    rw [map_mul,map_pow,map_mul π 2 d.z,d.collide,mul_zero,zero_pow (by decide)] at hz
    exact (mul_eq_zero.mp hz).resolve_left (ub.map π).ne_zero
  let m := taylor (-d.z) d.m
  obtain ⟨hm,hdeg,hsmall⟩ := quartic d.collide hp d.monic d.degree
  obtain ⟨v,hv⟩ := value_root (m.coeff 2) (n:=2) (by decide)
  obtain ⟨w,hw⟩ := value_root (m.coeff 1) (n:=3) (by decide)
  obtain ⟨c,hc⟩ := value_root (m.coeff 0) (n:=4) (by decide)
  obtain ⟨f,hf⟩ := value_root d.a (n:=5) (by decide)
  obtain ⟨g,hg⟩ := value_root (d.a*d.z^7) (n:=12) (by decide)
  obtain ⟨k,hk⟩ := value_root δ (n:=6) (by decide)
  let xs := [m.coeff 3,v,w,c,f,g,k]
  obtain ⟨t,ht,hd⟩ := choose_common xs (by simp [xs])
  obtain ⟨x,hx⟩ := hd (m.coeff 3) (by simp [xs])
  obtain ⟨y,hy⟩ := hd v (by simp [xs])
  obtain ⟨r,hr⟩ := hd w (by simp [xs])
  obtain ⟨q,hq⟩ := hd c (by simp [xs])
  obtain ⟨A,hA⟩ := hd f (by simp [xs])
  obtain ⟨U,hU⟩ := hd g (by simp [xs])
  obtain ⟨D,hD⟩ := hd k (by simp [xs])
  have nt : t≠0 := by
    intro he
    apply nd
    rw [← hk,hD,he,zero_mul,zero_pow (by decide)]
  simp only [xs,List.mem_cons,List.not_mem_nil,or_false] at ht
  have rt : π t=0 := by
    rcases ht with he|he|he|he|he|he|he <;> rw [he]
    · exact hsmall 1 (by decide) (by decide)
    · exact root_zero hv (hsmall 2 (by decide) (by decide))
    · exact root_zero hw (hsmall 3 (by decide) (by decide))
    · exact root_zero hc (hsmall 4 (by decide) (by decide))
    · exact root_zero hf ha
    · exact root_zero hg (by rw [map_mul,ha,zero_mul])
    · exact root_zero hk rd
  let s : Scale V (ResidueField V) := ⟨π,t,β,nt,rt,ub,two_unit V⟩
  refine ⟨s,rfl,rfl,⟨⟨x,y^2,r^3,q^4,A^5,U^12,D^6,d.distance,d.collide,?_,hdeg,?_,hx,
    ?_,?_,?_,?_,?_,?_,?_⟩⟩⟩
  · change d.a*d.z^8*3985034625=19*(d.b*3985034625)
    rw [d.relation,mul_assoc]
  · rw [← hdeg,coeff_natDegree,hm.leadingCoeff]
  · change m.coeff 2=t^2*y^2
    rw [← hv,hy,mul_pow]
  · change m.coeff 1=t^3*r^3
    rw [← hw,hr,mul_pow]
  · change m.coeff 0=t^4*q^4
    rw [← hc,hq,mul_pow]
  · rw [← hf,hA,mul_pow]
  · rw [← hg,hU,mul_pow]
  · change (2*d.z)^19=t^6*β*D^6
    rw [hδ,← hk,hD,mul_pow]
    ring
  · change π x≠0 ∨ π (y^2)≠0 ∨ π (r^3)≠0 ∨ π (q^4)≠0 ∨ π (A^5)≠0 ∨ π (U^12)≠0 ∨ π (D^6)≠0
    rcases ht with he|he|he|he|he|he|he
    · exact .inl (by simpa only [pow_one] using nz_quotient (n:=1) nt (he.trans hx))
    · exact .inr (.inl (nz_quotient nt (he.trans hy)))
    · exact .inr (.inr (.inl (nz_quotient nt (he.trans hr))))
    · exact .inr (.inr (.inr (.inl (nz_quotient nt (he.trans hq)))))
    · exact .inr (.inr (.inr (.inr (.inl (nz_quotient nt (he.trans hA))))))
    · exact .inr (.inr (.inr (.inr (.inr (.inl (nz_quotient nt (he.trans hU)))))))
    · exact .inr (.inr (.inr (.inr (.inr (.inr (nz_quotient nt (he.trans hD)))))))

end MF01.Hermite19.Pure
