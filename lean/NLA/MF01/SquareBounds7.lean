import NLA.MF01.ThreeShapes7

/-! The two square cases after implicit elimination. The argument uses
division by comparable elements and works for arbitrary value groups. -/
open IsLocalRing
namespace MF01.Square7
variable {R : Type*} [CommRing R] [IsDomain R] [PreValuationRing R]
local notation "π" => residue R

-- Each coefficient represents a whole integral remainder class.
structure Even (z u h : R) where
  a : R
  b : R
  c : R
  d : R
  e : R
  f : R
  g : R
  l : R
  m : R
  n : R
  p : R
  q : R
  r : R
  s : R
  t : R
  v : R
  w : R
  x : R
  y : R
  k : R
  i : R
  j : R
  a1 : π a=1
  b4 : π b=4
  e5 : π e=5
  f4 : π f=4
  g4 : π g=4
  l4 : π l=4
  n1 : π n=1
  w4 : π w=4
  k2 : π k=2
  y1 : π y=1
  eqF : a*h*u+b*u^7+c*z^7+d*h*z^3=0
  eqG : e*h^2+f*h*z*u+g*h*z^2+z^6*(p*u^2+q*u*z+r*z^2)=0
  eqH : l*h^2*u+m*h^2*z+n*h*z*u^2+s*h*z^2*u+t*h*z^3+v*z^5=0
  eqK : x*h^2*u+w*h^2*z+i*h*z*u^2+j*h*z^2*u+y*h*z^3+k*z^5=0

variable {z u h : R} [CharP (ResidueField R) 7]

lemma nz (i : ℕ) (hi : ¬ 7 ∣ i) : (i:ResidueField R) ≠ 0 :=
  fun h => hi ((CharP.cast_eq_zero_iff _ 7 _).mp h)

omit [IsDomain R] [CharP (ResidueField R) 7] in
lemma compare2 (a b : R) :
    ∃ t p q : R, a=t*p ∧ b=t*q ∧ (p=1 ∨ q=1) := by
  rcases (PreValuationRing.iff_dvd_total.mp (inferInstance : PreValuationRing R)).total a b
      with ⟨q,hq⟩|⟨p,hp⟩
  · exact ⟨a,1,q,(mul_one _).symm,hq,.inl rfl⟩
  · exact ⟨b,p,1,hp,(mul_one _).symm,.inr rfl⟩

lemma even_small (A : Even z u h) (hz : z≠0) (hs : π z=0) (hd : z ∣ u) : False := by
  obtain ⟨b,hb⟩ := hd
  obtain ⟨d,p,q,hp,hq,hn⟩ := compare2 h (z^2)
  have nd : d ≠ 0 := by intro e;rw [e,zero_mul] at hq;exact pow_ne_zero 2 hz hq
  subst u
  subst h
  have ef : A.a*p*b+A.b*q*z^4*b^7+A.c*q*z^4+A.d*p*z^2 = 0 := by
    apply mul_left_cancel₀ (mul_ne_zero nd hz)
    rw [mul_zero,← A.eqF]
    calc
      _ = A.a*(d*p)*(z*b)+A.b*(d*q)*z^5*b^7+A.c*(d*q)*z^5+A.d*(d*p)*z^3 := by ring
      _ = _ := by rw [← hq];ring
  have eg : A.e*p^2 + A.f*p*q*b + A.g*p*q + q^2*z^4*(A.p*b^2+A.q*b+A.r) = 0 := by
    apply mul_left_cancel₀ (pow_ne_zero 2 nd)
    rw [mul_zero,← A.eqG]
    calc
      _ = A.e*(d*p)^2+A.f*(d*p)*(d*q)*b+A.g*(d*p)*(d*q)+
          (d*q)^2*z^4*(A.p*b^2+A.q*b+A.r) := by ring
      _ = _ := by rw [← hq];ring
  have ek : A.x*p^2*b+A.w*p^2+A.i*p*q*b^2+A.j*p*q*b+A.y*p*q+A.k*q^2 = 0 := by
    apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 2 nd) hz)
    rw [mul_zero,← A.eqK]
    calc
      _ = A.x*(d*p)^2*z*b+A.w*(d*p)^2*z+A.i*(d*p)*(d*q)*z*b^2+
          A.j*(d*p)*(d*q)*z*b+A.y*(d*p)*(d*q)*z+A.k*(d*q)^2*z := by ring
      _ = _ := by rw [← hq];ring
  have lf := congrArg (residue R) ef
  have lg := congrArg (residue R) eg
  have lk := congrArg (residue R) ek
  simp only [map_add,map_mul,map_pow,map_zero,A.a1,hs,zero_pow (by decide : 4≠0),
    zero_pow (by decide : 2≠0),mul_zero,add_zero,one_mul] at lf
  simp only [map_add,map_mul,map_pow,map_zero,A.e5,A.f4,A.g4,A.w4,A.y1,A.k2,hs,
    zero_pow (by decide : 4≠0),mul_zero,zero_mul,add_zero,one_mul] at lg lk
  have g : π p * (5*π p+4*π q) = 0 := by linear_combination lg - 4*π q*lf
  have k : 4*(π p)^2 + π p*π q + 2*(π q)^2 = 0 := by
    linear_combination lk - (π A.x*π p + π A.i*π q*π b + π A.j*π q) * lf
  have z0 : π p=0 ∧ π q=0 := by
    have h2 : (2:ResidueField R)≠0 := by exact_mod_cast nz (R:=R) 2 (by decide)
    have h7 : (7:ResidueField R)=0 := by exact_mod_cast CharP.cast_eq_zero (ResidueField R) 7
    rcases mul_eq_zero.mp g with he|he
    · rw [he,zero_pow (by decide : 2≠0),mul_zero,zero_mul,zero_add,zero_add] at k
      exact ⟨he,eq_zero_of_pow_eq_zero ((mul_eq_zero.mp k).resolve_left h2)⟩
    · have ht : π p = 2*π q := by
        apply mul_left_cancel₀ h2
        linear_combination -he + (π p)*h7
      rw [ht] at k
      have hq' : (π q)^2 = 0 := by linear_combination -k + 3*(π q)^2*h7
      have hu := eq_zero_of_pow_eq_zero hq'
      exact ⟨by rw [ht,hu,mul_zero],hu⟩
  rcases hn with he|he
  · exact one_ne_zero ((map_one (residue R)).symm.trans (he ▸ z0.1))
  · exact one_ne_zero ((map_one (residue R)).symm.trans (he ▸ z0.2))


lemma even_large (A : Even z u h) (hz : z≠0) (hs : π z=0)
    (hu : π u = 0) (hd : ¬ z ∣ u) : False := by
  obtain ⟨v,hv⟩ := ((PreValuationRing.iff_dvd_total.mp (inferInstance : PreValuationRing R)).total z u).resolve_left hd
  have hv0 : π v = 0 := by
    by_contra hn
    obtain ⟨b,hb⟩ := ((residue_ne_zero_iff_isUnit v).mp hn).exists_right_inv
    exact hd ⟨b,by rw [hv,mul_assoc,hb,mul_one]⟩
  have nu : u≠0 := left_ne_zero_of_mul (hv ▸ hz : u*v≠0)
  subst z
  have hf : h*(A.a+A.d*u^2*v^3) = u^6*(-(A.b+A.c*v^7)) := by
    apply mul_left_cancel₀ nu
    linear_combination A.eqF
  have ha : IsUnit (A.a+A.d*u^2*v^3) := by
    apply (residue_ne_zero_iff_isUnit _).mp
    simp [hu,A.a1]
  obtain ⟨k,hk⟩ := (ha.dvd_mul_right (a:=u^6) (b:=h)).mp ⟨_,hf⟩
  subst h
  have ek : k*(A.a+A.d*u^2*v^3) = -(A.b+A.c*v^7) := by
    apply mul_left_cancel₀ (pow_ne_zero 6 nu)
    rw [← mul_assoc,hf]
  have hk : π k = -4 := by
    simpa [hu,hv0,A.a1,A.b4] using congrArg (residue R) ek
  let T := A.f*k + A.g*k*v + v^5*(A.p+A.q*v+A.r*v^2)
  have ht : π T = 4*π k := by simp [T,A.f4,hv0]
  have nk : π k ≠ 0 := by rw [hk,neg_ne_zero];exact Sat7.four_ne
  have htu : IsUnit T := (residue_ne_zero_iff_isUnit _).mp
    (by rw [ht];exact mul_ne_zero Sat7.four_ne nk)
  have gg : (u*v)*T = u^5*(-(A.e*k^2)) := by
    apply mul_left_cancel₀ (pow_ne_zero 7 nu)
    dsimp [T]
    linear_combination A.eqG
  obtain ⟨r,hr⟩ := (htu.dvd_mul_right (a:=u^5) (b:=u*v)).mp ⟨_,gg⟩
  have hv : v=u^4*r := by
    apply mul_left_cancel₀ nu
    rw [hr];ring
  subst v
  have g : r*T= -(A.e*k^2) := by
    apply mul_left_cancel₀ (pow_ne_zero 5 nu)
    rw [← mul_assoc,← hr,gg]
  have l : A.l*k^2+A.m*k^2*(u^4*r)+A.n*k*r+A.s*k*r*(u^4*r)+
      A.t*k*r*(u^4*r)^2+A.v*u^12*r^5 = 0 := by
    apply mul_left_cancel₀ (pow_ne_zero 13 nu)
    linear_combination A.eqH
  have a := congrArg (residue R) g
  have b := congrArg (residue R) l
  simp only [map_mul,map_neg,map_pow,map_add,map_zero,ht,A.e5,A.l4,A.n1,hu,
    zero_pow (by decide : 4 ≠ 0),zero_pow (by decide : 12 ≠ 0),
    zero_pow (by decide : 2 ≠ 0),mul_zero,zero_mul,add_zero,one_mul] at a b
  have hn : (11 : ResidueField R) ≠ 0 := by exact_mod_cast nz (R:=R) 11 (by decide)
  apply mul_ne_zero hn (pow_ne_zero 2 nk)
  linear_combination 4*b - a

theorem no_even (A : Even z u h) (hz : z≠0) (hs : π z=0) (hu : π u=0) : False := by
  by_cases hd : z ∣ u
  · exact even_small A hz hs hd
  · exact even_large A hz hs hu hd


structure Shifted (z h : R) where
  a : R
  b : R
  c : R
  d : R
  e : R
  f : R
  g : R
  i : R
  j : R
  a5 : π a=5
  b1 : π b=1
  c0 : π c=0
  d1 : π d=1
  e4 : π e=4
  f5 : π f=5
  g3 : π g=3
  i5 : π i=5
  j5 : π j=5
  eqG : a*h^2+b*h*z+c*z^5=0
  eqH : d*h^2+e*h*z+f*z^5=0
  eqK : g*h^2+i*h*z+j*z^5=0

theorem no_shifted (A : Shifted z h) (hn : h≠0) : False := by
  let det := A.a*(A.e*A.j-A.f*A.i)+A.d*(A.c*A.i-A.b*A.j)+A.g*(A.b*A.f-A.c*A.e)
  have hd : det ≠ 0 := by
    have he : π det = -15 := by
      dsimp only [det]
      rw [map_add,map_add,map_mul,map_mul,map_mul]
      simp only [map_sub,map_mul,A.a5,A.b1,A.c0,A.d1,A.e4,A.f5,A.g3,A.i5,A.j5]
      ring
    intro hz
    rw [hz,map_zero,eq_comm,neg_eq_zero] at he
    exact (show (15:ResidueField R) ≠ 0 by exact_mod_cast nz (R:=R) 15 (by decide)) he
  apply mul_ne_zero hd (pow_ne_zero 2 hn)
  dsimp only [det]
  linear_combination (A.e*A.j-A.f*A.i)*A.eqG + (A.c*A.i-A.b*A.j)*A.eqH +
    (A.b*A.f-A.c*A.e)*A.eqK

end MF01.Square7
