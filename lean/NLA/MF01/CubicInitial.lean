import NLA.MF01.CubicData
import Mathlib.Tactic.LinearCombination

namespace MF01.Cubic19
variable {R : Type*} [CommRing R]

set_option maxHeartbeats 2000000

lemma initial_power (u v w : R) (h4 : f4 u v w=0) (h7 : b7 u v w=0)
    (h8 : b8 u v w=0) (hn : (19:R)=0) : u^13=0 := by
  dsimp [f4] at h4
  dsimp [b7] at h7
  dsimp [b8] at h8
  linear_combination ((-9)*u^7*v^1 +
    (7)*u^6*w^1 +
    (-6)*u^5*v^2 +
    (-2)*u^4*v^1*w^1 +
    (9)*u^3*v^3 +
    (-6)*u^3*w^2 +
    (-9)*u^1*v^4 +
    (-5)*u^1*v^1*w^2 +
    (8)*v^3*w^1 +
    (4)*w^3)*h4 +
    ((2)*u^6 +
    (3)*u^4*v^1 +
    (-4)*u^2*v^2 +
    (1)*v^3 +
    (2)*w^2)*h7 +
    ((5)*u^5 +
    (-3)*u^3*v^1 +
    (-2)*u^1*v^2 +
    (7)*v^1*w^1)*h8 +
    ((-37349)*u^13 +
    (435666)*u^11*v^1 +
    (-422478)*u^10*w^1 +
    (-1737620)*u^9*v^2 +
    (2869860)*u^8*v^1*w^1 +
    (2673390)*u^7*v^3 +
    (-1151604)*u^7*w^2 +
    (-4488384)*u^6*v^2*w^1 +
    (-1148686)*u^5*v^4 +
    (1794570)*u^5*v^1*w^2 +
    (-661008)*u^4*v^3*w^1 +
    (60152)*u^4*w^3 +
    (-284064)*u^3*v^5 +
    (3321696)*u^3*v^2*w^2 +
    (3469312)*u^2*v^4*w^1 +
    (-1945728)*u^2*v^1*w^3 +
    (103296)*u^1*v^6 +
    (-5325440)*u^1*v^3*w^2 +
    (82944)*u^1*w^4 +
    (-441344)*v^5*w^1 +
    (2400768)*v^2*w^3)*hn

def a7 (u v w : R) := (-67584)*u^6 +
    (516096)*u^4*v^1 +
    (-573440)*u^3*w^1 +
    (-1146880)*u^2*v^2 +
    (1966080)*u^1*v^1*w^1 +
    (655360)*v^3 +
    (-786432)*w^2
def d7 (v w : R) := (-786432)*v^1*w^1

lemma decomp7 (u v w : R) : b7 u v w = u*a7 u v w + v*d7 v w := by
  dsimp [b7,a7,d7];ring

def a8 (u v w : R) := (168960)*u^7 +
    (-1720320)*u^5*v^1 +
    (1835008)*u^4*w^1 +
    (5734400)*u^3*v^2 +
    (-10485760)*u^2*v^1*w^1 +
    (-6553600)*u^1*v^3 +
    (4718592)*u^1*w^2 +
    (12582912)*v^2*w^1
def d8 (v w : R) := (1310720)*v^3 +
    (-6291456)*w^2

lemma decomp8 (u v w : R) : b8 u v w = u*a8 u v w + v*d8 v w := by
  dsimp [b8,a8,d8];ring

def normalized_b7 (t u v w : R) := (-67584)*t^4*u^7 +
    (516096)*t^3*u^5*v^1 +
    (-573440)*t^2*u^4*w^1 +
    (-1146880)*t^2*u^3*v^2 +
    (1966080)*t^1*u^2*v^1*w^1 +
    (655360)*t^1*u^1*v^3 +
    (-786432)*u^1*w^2 +
    (-786432)*v^2*w^1

lemma scale_b7 (t u v w : R) : b7 (t*u) (t*v) (t*w) =
    t^3*normalized_b7 t u v w := by dsimp [b7,normalized_b7];ring

def normalized_b8 (t u v w : R) := (168960)*t^5*u^8 +
    (-1720320)*t^4*u^6*v^1 +
    (1835008)*t^3*u^5*w^1 +
    (5734400)*t^3*u^4*v^2 +
    (-10485760)*t^2*u^3*v^1*w^1 +
    (-6553600)*t^2*u^2*v^3 +
    (4718592)*t^1*u^2*w^2 +
    (12582912)*t^1*u^1*v^2*w^1 +
    (1310720)*t^1*v^4 +
    (-6291456)*v^1*w^2

lemma scale_b8 (t u v w : R) : b8 (t*u) (t*v) (t*w) =
    t^3*normalized_b8 t u v w := by dsimp [b8,normalized_b8];ring

def normalized_b9 (t u v w : R) := (-630784)*t^6*u^9 +
    (6684672)*t^5*u^7*v^1 +
    (-9175040)*t^4*u^6*w^1 +
    (-23855104)*t^4*u^5*v^2 +
    (57671680)*t^3*u^4*v^1*w^1 +
    (31457280)*t^3*u^3*v^3 +
    (-35651584)*t^2*u^3*w^2 +
    (-88080384)*t^2*u^2*v^2*w^1 +
    (-10485760)*t^2*u^1*v^4 +
    (75497472)*t^1*u^1*v^1*w^2 +
    (16777216)*t^1*v^3*w^1 +
    (-16777216)*w^3

lemma scale_b9 (t u v w : R) : b9 (t*u) (t*v) (t*w) =
    t^3*normalized_b9 t u v w := by dsimp [b9,normalized_b9];ring

def normalized_f4 (t u v w : R) := (-154)*t^2*u^4 +
    (672)*t^1*u^2*v^1 +
    (-768)*u^1*w^1 +
    (-384)*v^2

lemma scale_f4 (t u v w : R) : f4 (t*u) (t*v) (t*w) =
    t^2*normalized_f4 t u v w := by dsimp [f4,normalized_f4];ring

def normalized_f5 (t u v w : R) := (924)*t^3*u^5 +
    (-4928)*t^2*u^3*v^1 +
    (5376)*t^1*u^2*w^1 +
    (5376)*t^1*u^1*v^2 +
    (-6144)*v^1*w^1

lemma scale_f5 (t u v w : R) : f5 (t*u) (t*v) (t*w) =
    t^2*normalized_f5 t u v w := by dsimp [f5,normalized_f5];ring

def normalized_f6 (t u v w : R) := (-5852)*t^4*u^6 +
    (36960)*t^3*u^4*v^1 +
    (-39424)*t^2*u^3*w^1 +
    (-59136)*t^2*u^2*v^2 +
    (86016)*t^1*u^1*v^1*w^1 +
    (14336)*t^1*v^3 +
    (-24576)*w^2

lemma scale_f6 (t u v w : R) : f6 (t*u) (t*v) (t*w) =
    t^2*normalized_f6 t u v w := by dsimp [f6,normalized_f6];ring

end MF01.Cubic19
