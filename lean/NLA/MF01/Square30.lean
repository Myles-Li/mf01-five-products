import NLA.MF01.Data30

namespace MF01.ScalarRows.Data

def checkSquare (z : Data) (r : ℤ) (p q h j l e : T) (k : ℤ) : Bool :=
  k != 0 && TriPoly.checkDot r [(z.j7,p),(z.w15,q),(z.w14,h),(z.w13,j),
    (z.ell,l),(z.e,e),(z.delta,TriPoly.mul (c (-k)) z.delta)]

end MF01.ScalarRows.Data
