import NLA.MF01.JetTable19

/-! More compact storage for larger tables. An entry groups all
    numerators at the same monomial. Deserialization itself is outside
    the trusted mathematical argument. -/
namespace MF01.JetRadix.Bucket

structure Col where
  a : ℕ
  b : ℕ
  factor : ℕ
  m : ℕ
  s : ℕ
  q : ℕ
  l : ℕ
  vals : ℕ

def unpack (t n : ℕ) (c : Col) : ℕ → ℕ → Terms
  | 0, _ => []
  | k+1, v =>
    let bytes := v/32%128
    let code := 2^(8*bytes)
    let x := v/4096
    let i := if t=0 then v%32 else 0
    let next := unpack t n c k (x/code)
    if t=0 ∨ t=v%32 then
      (⟨i,c.a,c.b,n-(c.a+9*c.b)⟩,(c.factor:ℤ)*signed (x%code)) :: next
    else next

def get (n t : ℕ) (read : Col → ℕ) (c : Col) :=
  unpack t n c (read c%32) (read c/32)

def load (xs : List (List Col)) (read : Col → ℕ) (t : ℕ) : Seq :=
  (List.range xs.length).map fun i =>
    ((xs.getD i []).flatMap (get i t read))

def tables (d : ℤ) (xs : List (List Col)) : Axial.Tables :=
  ⟨d,load xs Col.m 0,load xs Col.s 0,load xs Col.q 0,load xs Col.l 0,
     load xs Col.vals 1,load xs Col.vals 2,load xs Col.vals 3⟩

def square (d : ℤ) (n : ℕ) (xs : List (List Col)) : System :=
  ⟨Axial.endpoint n,Axial.correction n true,19,tables d xs⟩

end MF01.JetRadix.Bucket
