import NLA.MF01.TwinsLowerTransverse

/-! The first and last columns have the same endpoint weights. Obtain
the last column directly, before selecting any auxiliary basis. -/
open Polynomial IsLocalRing
namespace MF01.LastGate.ContactLift.Ends.Twins
open Zoom
variable {V : ValuationSubring AlgClosureReal} {c : IntegralUnit V 12 14}
local notation "π" => residue V
variable {f : Frame c} {g : Blocks f} {r : Roots g}
variable {z : Chart r} {H j : ResidueField V} {I Z Q : V[X]} {w : V}
variable {b : ResidueField V}

variable {x y u v t a : V} {B D : V[X]} {P U : (ResidueField V)[X]}

lemma Depth.square_degree (h : Depth z H j I Z Q w) : Q.natDegree≤6 := by
  rw [← natDegree_C_mul z.live,← h.square]
  obtain ⟨h8,h7⟩ := leading_pair h.full.cap h.full.cap
  obtain ⟨ht,hs⟩ := h.full.head
  refine trim (n:=6) (trim (n:=7) (natDegree_sub_le _ _ |>.trans
    (max_le (by rw [natDegree_pow];have := h.full.cap;omega)
      ((natDegree_C_mul_le _ _).trans c.prog.degB))) ?_) ?_
  · rw [coeff_sub,coeff_C_mul,sq I,h8,ht,c.prog.topB];ring
  rw [coeff_sub,coeff_C_mul,sq I,h7,ht]
  linear_combination z.h*hs

noncomputable def squareJet {F : Type*} [Field F] (H x y : F) (U : F[X]) :=
    (C x+C y*X+C H*X^2)^2-C (H^2)*U

lemma Values.square_jet (e : Values t I P U H x y)
    (ht : t≠0) (hs : π t=0) (ha : π a=H)
    (hb : B.comp (C t*X)=C (t^4)*D) (hd : D.map π=U) (hq : I^2-C (a^2)*B=C t*Q) :
    ∃ L : V[X], Q.comp (C t*X)=C (t^3)*L ∧ L.map π=squareJet H (π x) (π y) U := by
  obtain ⟨F,hF,hf⟩ := Window.tail t I
  let W := C x+C y*X+X^2*F.comp (C t*X)
  have hw : I.comp (C t*X)=C (t^2)*W := by
    rw [hF,e.constant,e.linear];unfold W;simp only [map_mul,map_pow];ring
  refine ⟨W^2-C (a^2)*D,?_,?_⟩
  · have hh := congrArg (fun G : V[X] => G.comp (C t*X)) hq
    rw [sub_comp,pow_comp,hw,mul_comp,C_comp,hb,mul_comp,C_comp] at hh
    apply mul_left_cancel₀ (C_ne_zero.mpr ht)
    simp only [map_pow] at hh ⊢
    linear_combination -hh
  have hh : W.map π=C (π x)+C (π y)*X+C H*X^2 := by
    unfold W
    rw [Polynomial.map_add,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_mul,
      Polynomial.map_C,Polynomial.map_C,Polynomial.map_X,Polynomial.map_pow,
      Polynomial.map_X,map_shrunk hs,← coeff_zero_eq_eval_zero,coeff_map,hf,e.second,mul_comm (X^2)]
  rw [Polynomial.map_sub,Polynomial.map_pow,hh,Polynomial.map_mul,Polynomial.map_C,map_pow,ha,
    hd,squareJet]

theorem Depth.square_jets (h : Depth z H j I Z Q w) (e : Both z H I x y u v) :
    ∃ L R : V[X], EndJets Q z.t L R ∧
      L.map π=squareJet H (π x) (π y) (z.U.map π) ∧
      R.map π=squareJet H (π u) (π v) (z.W.map π) := by
  obtain ⟨_,D,_,_,hD,hd⟩ := z.zoom_left
  obtain ⟨_,E,_,_,hE,he⟩ := z.zoom_right
  have hr := congrArg (taylor (1:V)) h.square
  rw [map_sub,taylor_pow,taylor_mul,taylor_C,taylor_mul,taylor_C] at hr
  obtain ⟨L,hL,hl⟩ := e.left.square_jet z.live z.small h.toInitial.top hD hd h.square
  obtain ⟨R,hR,hR'⟩ := e.right.square_jet z.live z.small h.toInitial.top hE he hr
  exact ⟨L,R,⟨lower_coefficients z.live hL,lower_coefficients z.live hR⟩,hl,hR'⟩

end MF01.LastGate.ContactLift.Ends.Twins
