import NLA.MF01.CRTData22
import NLA.MF01.TwoVariables22
import NLA.MF01.OrbitLift

open Polynomial
namespace MF01.Chart22
open Digits13 Digits13.Form LastGate
variable {F : Type*} [Field F] {x y z l t : F}

lemma polyB_eq : ev x y z polyB=ParamCheck.val x Orbit.B := by
  norm_num [polyB,Orbit.B,ParamCheck.val,Form.row,Form.ev,Form.X₁]

lemma polyC_eq : ev x y z polyC=ParamCheck.val x Orbit.C := by
  norm_num [polyC,Orbit.C,ParamCheck.val,Form.row,Form.ev,Form.X₁]

variable [CharP F 13]

theorem lift_two (hx : x≠0) (h : scaledTests x (x*y) (x*z) l t) :
    ParamCheck.val x Orbit.B=0 ∧ x*y=ParamCheck.val x Orbit.C := by
  obtain ⟨h0,h1,h2,h3⟩ := two_variables hx h
  have hz (a b c d : Form) : ev x y z (lin a b c d)=0 := by
    simp only [lin,ev_add,ev_mul,h0,h1,h2,h3,mul_zero,add_zero]
  have hb := Form.same x y z checkB
  have hc := Form.same x y z checkC
  rw [hz,ev_mul,ev_pow,ev_X₁,polyB_eq] at hb
  rw [hz,ev_mul,ev_pow,ev_X₁,ev_sub,ev_mul,ev_X₁,ev_X₂,polyC_eq] at hc
  exact ⟨(mul_eq_zero.mp hb).resolve_left (pow_ne_zero _ hx),
    sub_eq_zero.mp ((mul_eq_zero.mp hc).resolve_left (pow_ne_zero _ hx))⟩

theorem exclude (h : scaledTests x y z l t) : False := by
  have hx := h.nonzero_b
  have hh : scaledTests x (x*(y/x)) (x*(z/x)) l t := by
    rwa [mul_div_cancel₀ _ hx,mul_div_cancel₀ _ hx]
  obtain ⟨hb,hc⟩ := lift_two hx hh
  rw [mul_div_cancel₀ _ hx] at hc
  exact Orbit.exclude_bc h hb hc

end MF01.Chart22

namespace MF01.LastGate
variable {F : Type*} [Field F] [CharP F 13]

theorem Depressed.Data.theta_zero {U W A G : F[X]} {θ l : F} (h : Depressed.Data U W A G θ l) :
    θ=0 := by
  by_contra ht
  exact Chart22.exclude (h.scaled ht).2.2

theorem Core.sextic_zero {a b : ℕ} (r : Core F a b) (hu : r.top.natDegree≤6) : r.θ=0 :=
  (Depressed.data r hu).theta_zero

end MF01.LastGate
