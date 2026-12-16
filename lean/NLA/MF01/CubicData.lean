import NLA.MF01.Truncated19

/-! Integral formulas for the scaled cubic perturbation. -/
namespace MF01.Cubic19

variable {R : Type*} [CommRing R]

set_option maxHeartbeats 2000000
set_option linter.unusedVariables false

def h1 (u v w : R) : R := (4)*u^1

def h2 (u v w : R) : R := (-8)*u^2 +
    (32)*v^1

def h3 (u v w : R) : R := (32)*u^3 +
    (-128)*u^1*v^1 +
    (256)*w^1

def h4 (u v w : R) : R := (-160)*u^4 +
    (768)*u^2*v^1 +
    (-1024)*u^1*w^1 +
    (-512)*v^2

def h5 (u v w : R) : R := (896)*u^5 +
    (-5120)*u^3*v^1 +
    (6144)*u^2*w^1 +
    (6144)*u^1*v^2 +
    (-8192)*v^1*w^1

def h6 (u v w : R) : R := (-5376)*u^6 +
    (35840)*u^4*v^1 +
    (-40960)*u^3*w^1 +
    (-61440)*u^2*v^2 +
    (98304)*u^1*v^1*w^1 +
    (16384)*v^3 +
    (-32768)*w^2

def f1 (u v w : R) : R := (2)*u^1

def f2 (u v w : R) : R := (-6)*u^2 +
    (16)*v^1

def f3 (u v w : R) : R := (28)*u^3 +
    (-96)*u^1*v^1 +
    (128)*w^1

def f4 (u v w : R) : R := (-154)*u^4 +
    (672)*u^2*v^1 +
    (-768)*u^1*w^1 +
    (-384)*v^2

def f5 (u v w : R) : R := (924)*u^5 +
    (-4928)*u^3*v^1 +
    (5376)*u^2*w^1 +
    (5376)*u^1*v^2 +
    (-6144)*v^1*w^1

def f6 (u v w : R) : R := (-5852)*u^6 +
    (36960)*u^4*v^1 +
    (-39424)*u^3*w^1 +
    (-59136)*u^2*v^2 +
    (86016)*u^1*v^1*w^1 +
    (14336)*v^3 +
    (-24576)*w^2

def b7 (u v w : R) : R := (-67584)*u^7 +
    (516096)*u^5*v^1 +
    (-573440)*u^4*w^1 +
    (-1146880)*u^3*v^2 +
    (1966080)*u^2*v^1*w^1 +
    (655360)*u^1*v^3 +
    (-786432)*u^1*w^2 +
    (-786432)*v^2*w^1

def b8 (u v w : R) : R := (168960)*u^8 +
    (-1720320)*u^6*v^1 +
    (1835008)*u^5*w^1 +
    (5734400)*u^4*v^2 +
    (-10485760)*u^3*v^1*w^1 +
    (-6553600)*u^2*v^3 +
    (4718592)*u^2*w^2 +
    (12582912)*u^1*v^2*w^1 +
    (1310720)*v^4 +
    (-6291456)*v^1*w^2

def b9 (u v w : R) : R := (-630784)*u^9 +
    (6684672)*u^7*v^1 +
    (-9175040)*u^6*w^1 +
    (-23855104)*u^5*v^2 +
    (57671680)*u^4*v^1*w^1 +
    (31457280)*u^3*v^3 +
    (-35651584)*u^3*w^2 +
    (-88080384)*u^2*v^2*w^1 +
    (-10485760)*u^1*v^4 +
    (75497472)*u^1*v^1*w^2 +
    (16777216)*v^3*w^1 +
    (-16777216)*w^3

def b10 (u v w : R) : R := (2523136)*u^10 +
    (-28901376)*u^8*v^1 +
    (35127296)*u^7*w^1 +
    (117440512)*u^6*v^2 +
    (-245366784)*u^5*v^1*w^1 +
    (-199229440)*u^4*v^3 +
    (132120576)*u^4*w^2 +
    (478150656)*u^3*v^2*w^1 +
    (125829120)*u^2*v^4 +
    (-352321536)*u^2*v^1*w^2 +
    (-234881024)*u^1*v^3*w^1 +
    (67108864)*u^1*w^3 +
    (-16777216)*v^5 +
    (100663296)*v^2*w^2

def b11 (u v w : R) : R := (-9633792)*u^11 +
    (119275520)*u^9*v^1 +
    (-139460608)*u^8*w^1 +
    (-543162368)*u^7*v^2 +
    (1124073472)*u^6*v^1*w^1 +
    (1098907648)*u^5*v^3 +
    (-562036736)*u^5*w^2 +
    (-2852126720)*u^4*v^2*w^1 +
    (-922746880)*u^3*v^4 +
    (2214592512)*u^3*v^1*w^2 +
    (2415919104)*u^2*v^3*w^1 +
    (-402653184)*u^2*w^3 +
    (201326592)*u^1*v^5 +
    (-2013265920)*u^1*v^2*w^2 +
    (-268435456)*v^4*w^1 +
    (536870912)*v^1*w^3

def b12 (u v w : R) : R := (28901376)*u^12 +
    (-385351680)*u^10*v^1 +
    (440401920)*u^9*w^1 +
    (1945108480)*u^8*v^2 +
    (-3992977408)*u^7*v^1*w^1 +
    (-4580179968)*u^6*v^3 +
    (2030043136)*u^6*w^2 +
    (12079595520)*u^5*v^2*w^1 +
    (4949278720)*u^4*v^4 +
    (-10401873920)*u^4*v^1*w^2 +
    (-13421772800)*u^3*v^3*w^1 +
    (2684354560)*u^3*w^3 +
    (-2013265920)*u^2*v^5 +
    (13690208256)*u^2*v^2*w^2 +
    (3221225472)*u^1*v^4*w^1 +
    (-6442450944)*u^1*v^1*w^3 +
    (268435456)*v^6 +
    (-1073741824)*v^3*w^2 +
    (1073741824)*w^4

def hroot (x u v w : R) := x^6 +
    h1 u v w*x^5 +
    h2 u v w*x^4 +
    h3 u v w*x^3 +
    h4 u v w*x^2 +
    h5 u v w*x^1 +
    h6 u v w*x^0

def froot (x u v w : R) := x^6 +
    f1 u v w*x^5 +
    f2 u v w*x^4 +
    f3 u v w*x^3 +
    f4 u v w*x^2 +
    f5 u v w*x^1 +
    f6 u v w*x^0

def cubic (x u v w : R) := x^3+8*u*x^2+64*v*x+512*w

def e7 (u v w : R) := f1 u v w*f6 u v w + f2 u v w*f5 u v w + f3 u v w*f4 u v w + f4 u v w*f3 u v w + f5 u v w*f2 u v w + f6 u v w*f1 u v w

def e8 (u v w : R) := f2 u v w*f6 u v w + f3 u v w*f5 u v w + f4 u v w*f4 u v w + f5 u v w*f3 u v w + f6 u v w*f2 u v w

def e9 (u v w : R) := f3 u v w*f6 u v w + f4 u v w*f5 u v w + f5 u v w*f4 u v w + f6 u v w*f3 u v w

def e10 (u v w : R) := f4 u v w*f6 u v w + f5 u v w*f5 u v w + f6 u v w*f4 u v w

def e11 (u v w : R) := f5 u v w*f6 u v w + f6 u v w*f5 u v w

def e12 (u v w : R) := f6 u v w*f6 u v w

lemma hsq (x u v w : R) : (hroot x u v w)^2 - x^9*cubic x u v w =
    b7 u v w*x^5 +
    b8 u v w*x^4 +
    b9 u v w*x^3 +
    b10 u v w*x^2 +
    b11 u v w*x^1 +
    b12 u v w*x^0 := by
  dsimp [hroot,cubic,h1,h2,h3,h4,h5,h6,b7,b8,b9,b10,b11,b12]
  ring

lemma fsq (x u v w : R) : (froot x u v w)^2 - x^6*hroot x u v w =
    e7 u v w*x^5 +
    e8 u v w*x^4 +
    e9 u v w*x^3 +
    e10 u v w*x^2 +
    e11 u v w*x^1 +
    e12 u v w*x^0 := by
  dsimp [froot,hroot,f1,f2,f3,f4,f5,f6,h1,h2,h3,h4,h5,h6,e7,e8,e9,e10,e11,e12]
  ring

lemma combo10 (u v w : R) : 5 * b10 u v w =
    ((-16)*u^3 +
    (64)*u^1*v^1 +
    (-128)*w^1)*b7 u v w +
    ((16)*u^2 +
    (-64)*v^1)*b8 u v w +
    ((-14)*u^1)*b9 u v w := by
  dsimp [b10,b7,b8,b9]
  ring

lemma combo11 (u v w : R) : 55 * b11 u v w =
    ((-288)*u^4 +
    (1792)*u^2*v^1 +
    (-1024)*u^1*w^1 +
    (-2560)*v^2)*b7 u v w +
    ((-832)*u^3 +
    (3328)*u^1*v^1 +
    (-2560)*w^1)*b8 u v w +
    ((648)*u^2 +
    (-800)*v^1)*b9 u v w := by
  dsimp [b11,b7,b8,b9]
  ring

lemma combo12 (u v w : R) : 55 * b12 u v w =
    ((12480)*u^5 +
    (-70144)*u^3*v^1 +
    (81920)*u^2*w^1 +
    (80896)*u^1*v^2 +
    (-90112)*v^1*w^1)*b7 u v w +
    ((3200)*u^4 +
    (-15616)*u^2*v^1 +
    (7680)*u^1*w^1 +
    (11264)*v^2)*b8 u v w +
    ((-3000)*u^3 +
    (6624)*u^1*v^1 +
    (-3520)*w^1)*b9 u v w := by
  dsimp [b12,b7,b8,b9]
  ring

lemma b7_wt (t u v w : R) : b7 (t*u) (t^2*v) (t^3*w) =
    t^7*b7 u v w := by dsimp [b7];ring

lemma b8_wt (t u v w : R) : b8 (t*u) (t^2*v) (t^3*w) =
    t^8*b8 u v w := by dsimp [b8];ring

lemma b9_wt (t u v w : R) : b9 (t*u) (t^2*v) (t^3*w) =
    t^9*b9 u v w := by dsimp [b9];ring

lemma f1_wt (t u v w : R) : f1 (t*u) (t^2*v) (t^3*w) =
    t^1*f1 u v w := by dsimp [f1];ring

lemma f2_wt (t u v w : R) : f2 (t*u) (t^2*v) (t^3*w) =
    t^2*f2 u v w := by dsimp [f2];ring

lemma f3_wt (t u v w : R) : f3 (t*u) (t^2*v) (t^3*w) =
    t^3*f3 u v w := by dsimp [f3];ring

lemma f4_wt (t u v w : R) : f4 (t*u) (t^2*v) (t^3*w) =
    t^4*f4 u v w := by dsimp [f4];ring

lemma f5_wt (t u v w : R) : f5 (t*u) (t^2*v) (t^3*w) =
    t^5*f5 u v w := by dsimp [f5];ring

lemma f6_wt (t u v w : R) : f6 (t*u) (t^2*v) (t^3*w) =
    t^6*f6 u v w := by dsimp [f6];ring

end MF01.Cubic19
