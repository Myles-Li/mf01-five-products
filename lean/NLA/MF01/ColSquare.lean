import NLA.MF01.ColTail
import NLA.MF01.Binomial19

open Polynomial MF01.Hermite19

namespace MF01.Terms19.ColPack.AtZero

open Duo
open Expr (applyAt data)

variable {F : Type*} [Field F] [CharP F 19] (x : Point F) (b : F)
variable {S B L E : F[X]}

def shapes (u k : F) := (k-3*u^2)*(k-6*u^2)*(k^2+13*u^2*k+16*u^4)

def slope (u k : F) := 10*k^2 + 2*u^2*k + 3*u^4

lemma nz_slope {u k : F} (hu : u ≠ 0) (hc : shapes u k=0) : slope u k ≠ 0 := by
  intro hv
  have hn : (19:F)=0 := by exact_mod_cast CharP.cast_eq_zero F 19
  apply pow_ne_zero 10 hu
  dsimp [shapes] at hc
  dsimp [slope] at hv
  linear_combination (6*k+8*u^2)*hc + (7*k^3+3*u^2*k^2+4*u^4*k+5*u^6)*hv -
    (122*u^10+130*u^8*k-3*u^6*k^2-21*u^4*k^3+4*u^2*k^4+4*k^5)*hn

lemma coordinates (h : Six (poly x b) S B L E) (hx : x.y ≠ 0) :
    ∃ k, x.z=5*x.y^2+2*k ∧ x.w=x.y*k ∧ x.a=k^2 ∧ x.b=0 := by
  obtain ⟨hL,hQ,hA⟩ := classify x b h hx
  have hn : (19:F)=0 := by exact_mod_cast CharP.cast_eq_zero F 19
  have h2 : (2:F) ≠ 0 := by exact_mod_cast cast19_ne (F:=F) 2 (by decide)
  have h4 : (4:F) ≠ 0 := by exact_mod_cast cast19_ne (F:=F) 4 (by decide)
  let k := 10*(x.z-5*x.y^2)
  have hk : x.z=5*x.y^2+2*k := by
    dsimp [k]
    linear_combination -(x.z-5*x.y^2)*hn
  rw [Cross.second,hL,mul_zero,add_zero,hk] at hQ
  rw [Cross.relation,hk] at hL
  refine ⟨k,hk,?_,?_,hA⟩
  · apply mul_left_cancel₀ h2
    linear_combination -hL
  · apply mul_left_cancel₀ h4
    linear_combination hQ

lemma value_shape {k : F} (hy : x.z=5*x.y^2+2*k) (hr : x.w=x.y*k) (hs : x.a=k^2)
    (ha : x.b=0) :
    value x b r9 = 3*x.y*shapes x.y k := by
  have hn : (19:F)=0 := by exact_mod_cast CharP.cast_eq_zero F 19
  have hh := cert_sound x (show cert Cross.p0 (data 9
    [(⟨4,0,0,0,1⟩,5),(⟨3,1,0,1,0⟩,1),(⟨3,0,2,0,0⟩,10),(⟨2,2,1,0,0⟩,11),
     (⟨2,1,0,0,1⟩,3),(⟨2,0,1,1,0⟩,3),(⟨1,4,0,0,0⟩,5),(⟨1,2,0,1,0⟩,3),
     (⟨1,1,2,0,0⟩,3),(⟨1,0,1,0,1⟩,3),(⟨1,0,0,2,0⟩,11),(⟨0,3,1,0,0⟩,1),
     (⟨0,2,0,0,1⟩,11),(⟨0,1,1,1,0⟩,3),(⟨0,0,3,0,0⟩,10),(⟨0,0,0,1,1⟩,1)])
    (data 9 []) = true by decide +kernel)
  rw [Duo.value,if_neg (by decide),mul_zero,add_zero,first,hh]
  norm_num [applyAt,read,mon,hy,hr,hs,ha,shapes]
  linear_combination (119*x.y^9+270*x.y^7*k+196*x.y^5*k^2+52*x.y^3*k^3+6*x.y*k^4)*hn

lemma value_slope {k : F} (hy : x.z=5*x.y^2+2*k) (hr : x.w=x.y*k) (hs : x.a=k^2) :
    applyAt x r17.snd = slope x.y k := by
  have hn : (19:F)=0 := by exact_mod_cast CharP.cast_eq_zero F 19
  have hh := cert_sound x (show cert r17.snd (data 4
    [(⟨4,0,0,0,0⟩,6),(⟨2,1,0,0,0⟩,12),(⟨1,0,1,0,0⟩,17),
     (⟨0,2,0,0,0⟩,18),(⟨0,0,0,1,0⟩,14)]) (data 4 []) = true by decide +kernel)
  rw [hh]
  norm_num [applyAt,read,mon,hy,hr,hs,slope]
  linear_combination (27*x.y^4+21*x.y^2*k+4*k^2)*hn

lemma genuine_square {k : F} (hy : x.z=5*x.y^2+2*k) (hr : x.w=x.y*k) (hs : x.a=k^2) :
    X^4+C x.y*X^3+C x.z*X^2+C x.w*X+C x.a =
      (X^2+C (10*x.y)*X+C k)^2 := by
  have hn : (19:F[X])=0 := by exact_mod_cast CharP.cast_eq_zero F[X] 19
  simp only [hy,hr,hs,map_add,map_mul,map_pow,map_ofNat]
  linear_combination -(C x.y*X^3+5*(C x.y)^2*X^2+C x.y*C k*X)*hn

lemma value_offset {k : F} (hy : x.z=5*x.y^2+2*k) (hr : x.w=x.y*k) (hs : x.a=k^2)
    (ha : x.b=0) : applyAt x r17.fst = 0 := by
  let q := X^14*(X^2+C (10*x.y)*X+C k)
  have he : poly x 0 = q^2 := by
    dsimp [q,poly]
    rw [mul_pow,← genuine_square x hy hr hs,ha,map_zero]
    ring
  have hh := coeff10 x 0 17 (by decide)
  have hd : q.natDegree ≤ 16 := by dsimp [q];compute_degree!
  rw [he,← pow_mul,power20_coeff q (hd.trans_lt (by decide))] at hh
  rw [coeff_eq_zero_of_natDegree_lt (hd.trans_lt (by decide : 16 < (320-17)%19)),
    mul_zero,Duo.value,zero_mul,add_zero] at hh
  exact hh

theorem square_cases (h : Six (poly x b) S B L E) (hx : x.y ≠ 0) :
    x.b=0 ∧ b=0 ∧ ∃ k, shapes x.y k=0 ∧
      X^4+C x.y*X^3+C x.z*X^2+C x.w*X+C x.a = (X^2+C (10*x.y)*X+C k)^2 := by
  obtain ⟨k,hy,hr,hs,ha⟩ := coordinates x b h hx
  obtain ⟨h9,h17,_,_⟩ := first_four x b (root_free h)
  have h3 : (3:F) ≠ 0 := by exact_mod_cast cast19_ne (F:=F) 3 (by decide)
  rw [value_shape x b hy hr hs ha] at h9
  have hc := (mul_eq_zero.mp h9).resolve_left (mul_ne_zero h3 hx)
  rw [Duo.value,value_offset x hy hr hs ha,if_pos (by decide),zero_add,value_slope x hy hr hs] at h17
  exact ⟨ha,(mul_eq_zero.mp h17).resolve_right (nz_slope hx hc),k,hc,genuine_square x hy hr hs⟩

end MF01.Terms19.ColPack.AtZero
