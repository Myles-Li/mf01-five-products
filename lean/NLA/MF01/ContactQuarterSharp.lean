import NLA.MF01.ContactTwice
import NLA.MF01.ContactJoint
import NLA.MF01.ContactIdeal

/-! When the upper gap has a nonzero cubic contact term, the
normalized local quartic error gains one extra power of X. -/
open Polynomial IsLocalRing
namespace MF01.LastGate.ContactLift.Quarter
open Local
variable {V : ValuationSubring AlgClosureReal} [CharP (ResidueField V) 13]
local notation "π" => residue V
variable {a b d e k : V} {S P A B J W : V[X]} {U : (ResidueField V)[X]}

lemma low_order (hd : d≠0) (ha : π a=0)
    {w : V} (hw : π w=0)
    {M : V[X]} (hm : low a (a^2*w)=C d*M) :
    X^3∣M.map π := by
  let c := -1848+1232*w-168*w^2
  have hc : π c≠0 := by
    simp only [c,map_add,map_sub,map_neg,map_mul,map_pow,map_ofNat,hw]
    norm_num
    exact_mod_cast (show ((1848:ℕ):ResidueField V)≠0 from fun h =>
      (by decide : ¬13∣1848) ((CharP.cast_eq_zero_iff _ 13 _).mp h))
  have hf := (read a (a^2*w)).1
  rw [hm,coeff_C_mul] at hf
  have hu : d∣a^5 := by
    apply Local.cancel_unit hc
    refine ⟨M.coeff 3,?_⟩
    rw [hf]
    unfold c first
    ring
  let T := C (8008-6776*w+1512*w^2-56*w^3)*X^2+
      C (a*(-42416+40656*w-11312*w^2+784*w^3))*X+
      C (a^2*(243364-262416*w+89544*w^2-9968*w^3+196*w^4))
  have he : low a (a^2*w)=C (first a (a^2*w))*X^3+C (a^5)*C a*T := by
    unfold low second T
    simp only [map_sub,map_add,map_mul,map_pow,map_ofNat,map_neg]
    ring
  obtain ⟨r,hr⟩ := hu
  have hM : M=C (M.coeff 3)*X^3+C r*C a*T := by
    apply mul_left_cancel₀ (C_ne_zero.mpr hd)
    rw [← hm,he,hr,← hf,map_mul,map_mul]
    ring
  rw [hM,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_mul,
    Polynomial.map_mul,Polynomial.map_C,Polynomial.map_C,Polynomial.map_C,ha,
    map_zero,mul_zero,zero_mul,add_zero,Polynomial.map_pow,Polynomial.map_X]
  exact dvd_mul_left _ _

lemma sharp (hd : d≠0) (he0 : e≠0) (hde : d=e*k) (hk : π k=0)
    {z : ResidueField V} (hz : z≠0) (h₃ : X^6∣A.map π-C z*X^3*(U^2)^2)
    (ha : π a=0) (hb : π b=0)
    (hu : U.eval 0≠0) (hB : B.map π=X^4*U)
    (hs : S.map π=X^8*U^2) (hw : W.map π=(U^2)^2)
    (hj : B^2-S=C e*J) (he : S^2-Local.block 7 (2*a) (2*b)*W=C d*A) :
    X^3∣J.map π := by
  have hc : IsCoprime X U := irreducible_X.coprime_iff_not_dvd.mpr (by
    rwa [X_dvd_iff,coeff_zero_eq_eval_zero])
  have h8 := monic8 (2*a) (2*b)
  have hi : (root8 (2*a) (2*b)).map π=X^8 := image8 π (by simp [ha]) (by simp [hb])
  have hdeg : (root8 (2*a) (2*b)).natDegree=8 := by
    rw [← h8.natDegree_map π,hi,natDegree_X_pow]
  have hx : root8 (2*a) (2*b)≠1 := by
    intro e
    rw [e,natDegree_one] at hdeg
    omega
  obtain ⟨N,hn,hdiv⟩ := transfer (U:=U^2) hd he h8 hx
    (by rw [sq8,hdeg];exact gap8 _ _) (by rwa [hi]) hw (by rw [hi];exact hc.pow)
  have hh : root8 (2*a) (2*b)^2∣S^2-C d*(A-W*N) := by
    refine ⟨W,?_⟩
    linear_combination he-W*hn
  obtain ⟨Q,L,hL,hQ⟩ := root_quotient (D:=U^2) hd h8 hx hh
    (by rwa [hi]) (by rw [hi];exact hc.pow)
  have hj' : B^2-root8 (2*a) (2*b)*Q=C e*(J+C k*L) := by
    rw [hde,map_mul] at hL
    linear_combination hj+hL
  have h4 := monic a b
  have hi4 := (image π ha hb).1
  have hdeg4 : (root a b).natDegree=4 := by
    rw [← h4.natDegree_map π,hi4,natDegree_X_pow]
  have hx4 : root a b≠1 := by
    intro e
    rw [e,natDegree_one] at hdeg4
    omega
  obtain ⟨M,hm,h4div⟩ := transfer (U:=U) he0 hj' h4 hx4
    (by rw [square,hdeg4];exact gap _ _) (by rwa [hi4]) hQ (by rw [hi4];exact hc.pow_left)
  rw [square] at hm
  rw [sq8] at hn
  rw [hi] at hdiv
  have hU : (U^2).eval 0≠0 := by simp [hu]
  have hx := read_local hU hdiv h₃ (by decide) (by decide)
  rw [coeff_map] at hx
  obtain ⟨hf,hg,hz8⟩ := read8 (2*a) (2*b)
  rw [hn,coeff_C_mul] at hf hg hz8
  obtain ⟨w,hw,hw0,-⟩ := bound8 hd (by simp [ha]) (hx.trans_ne hz) hf.symm hg.symm hz8.symm
  have hb' : b=a^2*(2*w) := by
    apply mul_left_cancel₀ (unit_two V (by decide : 2<13)).ne_zero
    rw [hw];ring
  rw [hb'] at hm
  have hM := low_order he0 ha (by rw [map_mul,hw0,mul_zero] : π (2*w)=0) hm
  rw [hi4,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_C,hk,
    map_zero,zero_mul,add_zero] at h4div
  exact (dvd_sub_left (dvd_mul_of_dvd_right hM _)).mp
    ((pow_dvd_pow _ (by decide : 3≤4)).trans h4div)

end MF01.LastGate.ContactLift.Quarter
