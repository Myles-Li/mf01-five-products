import NLA.MF01.TripleFrame
import NLA.MF01.TripleBlock
import NLA.MF01.IntegralRoots

/-! Keep both errors of the same program. The two endpoints
remain at zero and one throughout. -/
open Polynomial IsLocalRing
namespace MF01.LastGate.ContactLift.Ends.Twins
variable {V : ValuationSubring AlgClosureReal} {c : IntegralUnit V 12 14}
local notation "π" => residue V

structure Frame (c : IntegralUnit V 12 14) where
  d : V
  b : V
  u : V
  A : V[X]
  J : V[X]
  hd : d≠0
  hb : b≠0
  small : π b=0
  ratio : ∃ k, d=b*k ∧ π k=0
  value : c.θ=d*u
  upper : c.S^2-c.P=C d*A
  lower : c.B^2-c.S=C b*J
  live : A.map π≠0
  liveJ : J.map π≠0
  degree : (A.map π).natDegree≤12
  degreeJ : (J.map π).natDegree≤6
  skew : (A.map π).coeff 11= -6*(A.map π).coeff 12
  octic : c.B.map π=X^4*(X-1)^4
  half : c.S.map π=X^8*(X-1)^8
  output : c.P.map π=X^16*(X-1)^16

lemma Frame.tiny (f : Frame c) : π f.d=0 := by
  obtain ⟨k,hk,_⟩ := f.ratio
  rw [hk,map_mul,f.small,zero_mul]

theorem frame [CharP (ResidueField V) 13] (h : Earliest c 0)
    (hs : c.reduce.S=(X^4*(X-1)^4)^2) (hp : c.reduce.P=X^16*(X-1)^16) :
    Nonempty (Frame c) := by
  obtain ⟨b,w,G,J,hb,hb0,_,hG,hJ,_,hG0,hJ0,hJd,_⟩ := h.scale
  obtain ⟨d,u,A,hd,hθ,hA,ha⟩ := jet c
  have hS : c.reduce.S=T (ResidueField V)*(X^2*(X-1)) := by rw [hs,T];ring
  have hl : A.map π≠0 := by
    simpa using ha.nonconstant c.reduce.prog.degS c.reduce.prog.topS hS 0
  obtain ⟨k,_,hk0,hk⟩ := Pair.later hb hd (hG.symm.trans hA) hl hG0
  have hB : c.B.map π=X^4*(X-1)^4 := by
    change c.reduce.B=_
    rw [h.octic,Quarter.oct,map_zero,add_zero];ring
  refine ⟨⟨d,b,u,A,J,hd,hb,hb0,⟨k,hk,hk0⟩,hθ,hA,hJ,hl,hJ0,ha.degree,hJd,?_,hB,?_,hp⟩⟩
  · have he := skew c.prog.toSix
    rw [hA,coeff_C_mul,coeff_C_mul,mul_left_comm,mul_left_comm (3*c.P.coeff 31)] at he
    have hr := congrArg π (mul_left_cancel₀ hd he)
    have h31 : (c.P.map π).coeff 31= -16 := by
      change c.reduce.P.coeff 31=_
      rw [hp,coeff_X_pow_mul _ 16 15,
        show (X-1:(ResidueField V)[X])=X+C (-1) by simp [sub_eq_add_neg],coeff_X_add_C_pow]
      norm_num [Nat.choose]
    simp only [map_mul,map_ofNat,← coeff_map,h31] at hr
    have hn : (8:ResidueField V)≠0 := by
      exact_mod_cast (show ((8:ℕ):ResidueField V)≠0 from fun he => (by decide : ¬13∣8)
        ((CharP.cast_eq_zero_iff _ 13 8).mp he))
    apply mul_left_cancel₀ hn
    linear_combination hr
  change c.reduce.S=_
  rw [hs];ring

end MF01.LastGate.ContactLift.Ends.Twins
