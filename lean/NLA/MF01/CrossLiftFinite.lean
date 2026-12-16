import NLA.MF01.CrossLiftLineGate

open Polynomial
namespace MF01.LastGate.CrossLift.Simple
open Digits13 Digits13.Form
variable {F : Type*} [Field F] [CharP F 13] {r y : F}

structure Points (r y : F) : Prop where
  nonzero : r+7≠0
  special : r+4≠0
  linear : ev r y 0 dh=0
  common : ev r y 0 w=0
  equation : ev r y 0 gate=0
  shape : y=ev r y 0 curve
  first : ev r y 0 u.p.first≠0
  second : ev r y 0 u.q.first≠0

lemma points (h : u.Vanish r y) (hr : r+7≠0) : Points r y := by
  have hh : ev r y 0 dh=0 := (Form.same r y 0 dh_eq).symm.trans h.dep
  have ha : ev r y 0 da=0 := (Form.same r y 0 da_eq).symm.trans h.fst
  have hl : ev r y 0 dl=0 := (Form.same r y 0 dl_eq).symm.trans h.snd
  have hs : ev r y 0 ds=0 := (Form.same r y 0 ds_eq).symm.trans h.fst'
  have e4 : ev r y 0 4=4 := ev_num _ _ _ 4
  have e7 : ev r y 0 7=7 := ev_num _ _ _ 7
  have hn : r+4≠0 := by
    intro hz
    have he := Form.same r y 0 special_cert
    simp only [ev_add,ev_mul,ev_X₁,ev_one,e4,hh,hs,hz,mul_zero,add_zero] at he
    exact zero_ne_one he
  have hm := pow_ne_zero 4 hr
  have hw : ev r y 0 w=0 := by
    have hg := Form.same r y 0 generic_cert
    simp only [ev_add,ev_mul,ev_pow,ev_X₁,e4,e7,hh,ha,hl,mul_zero,add_zero] at hg
    exact (mul_eq_zero.mp hg.symm).resolve_left (mul_ne_zero (pow_ne_zero 27 hn) hm)
  refine ⟨hr,hn,hh,hw,?_,?_,?_,?_⟩
  · have he := Form.same r y 0 gate_cert
    simp only [ev_add,ev_mul,ev_pow,ev_X₁,e7,hh,hw,mul_zero,add_zero] at he
    exact (mul_eq_zero.mp he.symm).resolve_left hm
  · have he := Form.same r y 0 curve_cert
    simp only [ev_add,ev_sub,ev_mul,ev_pow,ev_X₁,ev_X₂,e7,hh,hw,mul_zero,add_zero] at he
    exact sub_eq_zero.mp ((mul_eq_zero.mp he.symm).resolve_left hm)
  · intro hp
    have hp' := (Form.same r y 0 pp_eq).symm.trans hp
    have he := Form.same r y 0 pu_cert
    simp only [ev_add,ev_mul,ev_pow,ev_X₁,e7,hh,hw,hp',mul_zero,add_zero] at he
    exact hm he.symm
  intro hq
  have hq' := (Form.same r y 0 qq_eq).symm.trans hq
  have he := Form.same r y 0 qu_cert
  simp only [ev_add,ev_mul,ev_pow,ev_X₁,e7,hh,hw,hq',mul_zero,add_zero] at he
  exact hm he.symm

end MF01.LastGate.CrossLift.Simple
