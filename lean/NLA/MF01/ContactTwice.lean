import NLA.MF01.ContactQuarter
import NLA.MF01.ContactRootQuotient

/-! The common scalar cannot support a nonzero local eighth-order
remainder and an integral next square-root gap simultaneously. -/
open Polynomial IsLocalRing
namespace MF01.LastGate.ContactLift.Quarter
open Local
variable {V : ValuationSubring AlgClosureReal} [CharP (ResidueField V) 13]
local notation "π" => residue V
variable {a b d : V} {S P A B J W : V[X]} {U : (ResidueField V)[X]}

lemma drop_low (hd : d≠0) (ha : π a=0) (hb : π b=0)
    {M N : V[X]} (hm : low a b=C d*M)
    (hn : low8 (2*a) (2*b)=C d*N) : N.map π=0 := by
  obtain ⟨hf,hg⟩ := read a b
  rw [hm,coeff_C_mul] at hf hg
  have hi := ideal a b
  rw [hn,← hf,← hg,map_mul,map_mul,mul_left_comm (C 2079),mul_assoc,mul_assoc,
    ← mul_add] at hi
  have he := congrArg (Polynomial.map π) (mul_left_cancel₀ (C_ne_zero.mpr hd) hi)
  obtain ⟨-,hx,hy⟩ := image π ha hb
  rw [Polynomial.map_mul,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_mul,hx,hy,
    mul_zero,mul_zero,add_zero,Polynomial.map_C,map_ofNat] at he
  have hu : (2079:ResidueField V)≠0 := by
    exact_mod_cast (show ((2079:ℕ):ResidueField V)≠0 from fun h =>
      (by decide : ¬13∣2079) ((CharP.cast_eq_zero_iff _ 13 _).mp h))
  exact (mul_eq_zero.mp he).resolve_left (C_ne_zero.mpr hu)

lemma twice (hd : d≠0) (ha : π a=0) (hb : π b=0)
    (hu : U.eval 0≠0) (hB : B.map π=X^4*U)
    (hs : S.map π=X^8*U^2) (hw : W.map π=(U^2)^2)
    (hj : B^2-S=C d*J) (he : S^2-Local.block 7 (2*a) (2*b)*W=C d*A) :
    X^8∣A.map π := by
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
  have hj' : B^2-root8 (2*a) (2*b)*Q=C d*(J+L) := by
    linear_combination hj+hL
  have h4 := monic a b
  have hi4 := (image π ha hb).1
  have hdeg4 : (root a b).natDegree=4 := by
    rw [← h4.natDegree_map π,hi4,natDegree_X_pow]
  have hx4 : root a b≠1 := by
    intro e
    rw [e,natDegree_one] at hdeg4
    omega
  obtain ⟨M,hm,-⟩ := transfer (U:=U) hd hj' h4 hx4
    (by rw [square,hdeg4];exact gap _ _) (by rwa [hi4]) hQ (by rw [hi4];exact hc.pow_left)
  rw [square] at hm
  rw [sq8] at hn
  rwa [hi,drop_low hd ha hb hm hn,mul_zero,sub_zero] at hdiv

theorem improve (hd : d≠0) (hz : π d=0)
    (hm : P.Monic) (hx : X^14∣P) (hB : B.map π=X^4*U)
    (hs : S.map π=X^8*U^2) (hu : U.eval 0≠0)
    (hj : B^2-S=C d*J) (he : S^2-P=C d*A) : X^8∣A.map π := by
  obtain ⟨r,s,W,hr,hs0,hw,hp⟩ := extract (m:=7) hm hx hs he hz
  have h2 := unit_two V (by decide : 2<13)
  obtain ⟨a,ha⟩ := (h2.dvd : (2:V)∣r)
  obtain ⟨b,hb⟩ := (h2.dvd : (2:V)∣s)
  subst r s
  rw [map_mul,map_ofNat] at hr hs0
  rw [hp] at he
  exact twice hd ((mul_eq_zero.mp hr).resolve_left two_unit13)
    ((mul_eq_zero.mp hs0).resolve_left two_unit13) hu hB hs hw hj he

end MF01.LastGate.ContactLift.Quarter
