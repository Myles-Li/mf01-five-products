import NLA.MF01.ResData22

open Polynomial
namespace MF01.Chart22
open Digits13 Digits13.Form LastGate LastGate.Relations
variable {F : Type*} [Field F] [CharP F 13] {x y z l t : F}

lemma cancel {i j n : ℕ} {p : Box} {g h : Form} (hx : x≠0) (hn : delta x 1≠0)
    (cert : test p n (g-(X₁^i*den^j)*h)=true)
    (hg : ev x y z g=0) : ev x y z h=0 := by
  have he := Form.same x y z cert
  rw [hg,ev_mul,ev_mul,ev_pow,ev_pow,ev_X₁,read_den] at he
  exact (mul_eq_zero.mp he.symm).resolve_left (mul_ne_zero (pow_ne_zero _ hx) (pow_ne_zero _ hn))

lemma read_quadratic (hx : x≠0) (hn : delta x 1≠0) (hq : ev x y z qForm=0) :
    ev x y z a₂*z^2+ev x y z a₁*z+ev x y z a₀=0 := by
  have he := cancel hx hn checkQ hq
  change ev x y z (stack [a₀,a₁,a₂])=0 at he
  rw [ev_stack,ev_stack,ev_stack,show stack []=0 from rfl,ev_zero] at he
  linear_combination he

lemma norm_zero {j n : ℕ} {p : Box} {g : Form} {H : List (List (List ℕ))}
    (hq : ev x y z a₂*z^2+ev x y z a₁*z+ev x y z a₀=0)
    (hn : delta x 1≠0)
    (cert : test p n (res H-den^j*g)=true) (hh : ev x y z (stack (H.map table))=0) :
    ev x y z g=0 := by
  have he := Form.same x y z cert
  rw [res,accum_zero x y z hq hh,ev_mul,ev_pow,read_den] at he
  exact (mul_eq_zero.mp he.symm).resolve_left (pow_ne_zero _ hn)

theorem two_variables (hx : x≠0) (h : scaledTests x (x*y) (x*z) l t) :
    ev x y z r0=0 ∧ ev x y z r1=0 ∧ ev x y z r2=0 ∧ ev x y z r3=0 := by
  have hn := h.1.2.1
  obtain ⟨eqQ,h0,h1,h2,h3⟩ := raw h
  have hq := read_quadratic hx hn eqQ
  rw [← pf_eq0] at h0
  rw [← pf_eq1] at h1
  rw [← pf_eq2] at h2
  rw [← pf_eq3] at h3
  exact ⟨norm_zero hq hn checkR0 (cancel hx hn checkH0 h0),
    norm_zero hq hn checkR1 (cancel hx hn checkH1 h1),
    norm_zero hq hn checkR2 (cancel hx hn checkH2 h2),
    norm_zero hq hn checkR3 (cancel hx hn checkH3 h3)⟩

end MF01.Chart22
