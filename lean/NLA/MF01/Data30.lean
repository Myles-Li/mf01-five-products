import NLA.MF01.ScalarRows

/-! A certificate format for the three-parameter derivative. The sign of
    D is negative, so that multiplying D by Y adds the correction to W. -/

namespace MF01.ScalarRows

structure Data where
  d : ℤ
  A : Series
  D : Series
  Y : Series
  H : List ℤ
  G : List ℤ
  K : List ℤ
  N : List ℤ
  j7 : T
  w15 : T
  w14 : T
  w13 : T
  ell : T
  e : T
  e7 : T
  e8 : T
  delta : T
  cj : ℤ
  cw15 : ℤ
  cw14 : ℤ
  cw13 : ℤ
  cl : ℤ
  ce : ℤ
  cd : ℤ

namespace Data

def lin (a b c d : ℤ) : T := [[[a,b],[c]],[[d]]]

def R (z : Data) (i : ℕ) : T := lin (z.H.getD i 0) (z.G.getD i 0)
  (z.K.getD i 0) (z.N.getD i 0)

def W (z : Data) (i : ℕ) : Expr := (c 1,z.R i) :: row z.A z.A i

def J (z : Data) (i : ℕ) : Expr := (c (-z.d),z.A.getD i []) :: row z.D z.D i

def F (z : Data) (i : ℕ) : Expr := z.W i ++ row z.D z.Y i

def setup (z : Data) (a b : ℕ) : Bool :=
  let fac := ZPoly.mul (ZPoly.pow [1,1] (a-1)) (ZPoly.pow [-1,1] (b-1))
  let g := -32*z.d*z.d
  z.d != 0 && z.cj != 0 && z.cw15 != 0 && z.cw14 != 0 && z.cw13 != 0 &&
  z.cl != 0 && z.ce != 0 && z.cd != 0 &&
  z.A.length == 17 && z.D.length == 9 && z.Y.length == 5 &&
  z.H.length == 33 && z.G.length == 33 && z.K.length == 33 && z.N.length == 33 &&
  z.A.getD 16 [] == c z.d && z.D.getD 8 [] == c (-z.d) && z.Y.getD 0 [] == [] &&
  ZPoly.diff z.H == ZPoly.scale g (0::0::0::fac) &&
  ZPoly.diff z.G == ZPoly.scale g (0::0::(fac ++ [0])) &&
  ZPoly.diff z.K == ZPoly.scale g (0::((fac ++ [0]) ++ [0])) &&
  ZPoly.diff z.N == ZPoly.scale g (((fac ++ [0]) ++ [0]) ++ [0])

def checkTop (z : Data) (r : ℤ) : Bool :=
  (List.range 17).all (fun i => TriPoly.checkDot r (z.W (16+i))) &&
  (List.range 9).all (fun i => TriPoly.checkDot r (z.J (8+i)))

def checkMiddle (z : Data) (r : ℤ) : Bool :=
  TriPoly.checkDot r ((c (-z.cj),z.j7) :: z.J 7) &&
  TriPoly.checkDot r ((c (-z.cw15),z.w15) :: z.W 15) &&
  TriPoly.checkDot r ((c (-z.cw14),z.w14) :: z.W 14) &&
  TriPoly.checkDot r ((c (-z.cw13),z.w13) :: z.W 13)

def checkQuot (z : Data) (r : ℤ) : Bool :=
  (List.range 4).all (fun i => TriPoly.checkDot r (z.F (9+i))) &&
  TriPoly.checkDot r [(c (2*z.d),z.Y.getD 3 []),(z.D.getD 7 [],z.Y.getD 4 []),
    (c (-z.cl),z.ell)]

def checkTail (z : Data) (r : ℤ) : Bool :=
  TriPoly.checkDot r ((c (-1),z.e8) :: z.F 8) &&
  TriPoly.checkDot r ((c (-1),z.e7) :: z.F 7) &&
  TriPoly.checkDot r [(c z.d,z.e7),(z.D.getD 7 [],z.e8),(c (-z.ce),z.e)] &&
  TriPoly.checkDot r [(c 1,lin (ZPoly.delta z.H) (ZPoly.delta z.G)
    (ZPoly.delta z.K) (ZPoly.delta z.N)),(c (-z.cd),z.delta)]

def checkElim (z : Data) (r : ℤ) (p q h j l e : T) (k : ℤ) : Bool :=
  k != 0 && TriPoly.checkDot r [(z.j7,p),(z.w15,q),(z.w14,h),(z.w13,j),
    (z.ell,l),(z.e,e),(z.delta,c (-k))]

end Data
end MF01.ScalarRows
