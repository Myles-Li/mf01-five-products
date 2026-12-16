import NLA.MF01.CrossLiftLineMatch

open Polynomial
namespace MF01.LastGate.CrossLift.Simple
open Digits13 Digits13.Form
variable {F : Type*} [Field F] [CharP F 13] {r z α β : F} {B D S L E T J : F[X]}

lemma direction (h : Face z D S B L E) (hg : Necessary z D B α β T J)
    (hd : D=poly r (z^2) u.d) (hb : B=poly r (z^2) u.b) :
    α*ev r (z^2) 0 u.p.first=β*z^14*ev r (z^2) 0 u.q.first := by
  have hc : comb α (β*z^14) (read B.coeff (D^11).coeff)
      (read B.coeff (wt (z^2)*D^2).coeff)=actual T := by
    rw [← read_comb,← hg.tests.packet h.rows.degB h.rows.topB]
    congr 1
    funext i
    rw [columns,wt_pascal,coeff_sub,coeff_C_mul,coeff_C_mul,mul_assoc (C (z^14)),
      coeff_C_mul,mul_assoc]
  rw [hb,hd,stk_pow r (z^2) eleven,stk_pow r (z^2) square,stk_mul_w r (z^2) pascal_eq] at hc
  have hh := congrArg Packet.first hc
  have et : ev r (z^2) 0 2=2 := ev_num _ _ _ 2
  simp only [comb,read,poly_coeff,actual,sub_eq_zero] at hh
  simp only [Model.p,Model.q,read,ev_sub,ev_mul,et]
  exact hh

structure Active (r z α β : F) : Prop where
  points : Points r (z^2)
  relation : α*ev r (z^2) 0 u.p.first=β*z^14*ev r (z^2) 0 u.q.first
  left : α≠0
  right : β≠0

lemma normalized (h : Face z D S B L E) (hg : Necessary z D B α β T J)
    (ha : D.coeff 2=1) (hb : D.coeff 1=r) (hc : D.coeff 0= -2-4*r)
    (hn : D.coeff 0≠0) : Active r z α β := by
  obtain ⟨dm,bm⟩ := matches_model h ha hb hc (z^2)
  have hx : r+7≠0 := by
    intro he
    apply hn
    linear_combination hc-4*he+2*(zero13 (F:=F))
  have hp := points (u.vanish dm bm square eleven pascal_eq hg h.unit
    h.degree.le h.rows.degB h.rows.topB) hx
  have he := direction h hg dm bm
  have h1 : α≠0 := by
    intro hz
    have hy := hg.nonzero.resolve_left (not_not.mpr hz)
    rw [hz,zero_mul] at he
    exact mul_ne_zero (mul_ne_zero hy (pow_ne_zero _ h.unit)) hp.second he.symm
  refine ⟨hp,he,h1,?_⟩
  intro hz
  rw [hz,zero_mul,zero_mul] at he
  exact mul_ne_zero h1 hp.first he

end MF01.LastGate.CrossLift.Simple
