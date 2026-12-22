"""Generate the field equations and a typed, unrolled arithmetic certificate."""
from pathlib import Path
from functools import reduce
import os
slice2=os.getenv('MF01_SLICE')=='2'
D=['z','c','d','e','g']
terms={}
class A:
 def __init__(self,field,cell,proof): self.f=field;self.c=cell;self.h=proof
 def __add__(a,b):
    b=val(b)
    return A(f'({a.f}+{b.f})',f'(add {a.c} {b.c})',f'({a.h}.sum {b.h})')
 def __mul__(a,b):
    b=val(b)
    return A(f'({a.f}*{b.f})',f'(mul {a.c} {b.c})',f'({a.h}.prod {b.h})')
 def __rmul__(a,b):return val(b)*a
 def __sub__(a,b):return a+12*val(b)
def val(x):
 if isinstance(x,A):return x
 return A(f'(↑{x} : F)' if x=='T' else str(x),f'(atom {x} zero)',f'(num p {x})')
def add(xs):return reduce(lambda a,b:a+b,xs,val(0))
def var(name,idx,power=1):
 w=['0']*5;w[idx]=str(power)
 return A('p.'+D[idx]+('^'+str(power) if power!=1 else ''),'(atom 1 ⟨'+','.join(w)+'⟩)','h'+name)
z,c,d,e,g=[var(u,i) for i,u in enumerate(D)]
Z=[val(1)]+[var('z'+str(i),0,i) for i in range(1,17)]
T=val('T')
Y=[val(1),12*(3*z),3*Z[2],12*Z[3]]
Q=[val(1),val(1)+2*z,T+3*Z[2],c,d,e]
if slice2:
 Y=[val(1),12*val(3),val(3),val(12)]
 Q=[val(1),val(2),z,c,d,e]
 Z[13]=val(1)
W=[add(Y[i]*Q[n-i] for i in range(4) if 0<=n-i<=5) for n in range(9)]
P=W+[val(0)]*4+[12*Z[13]*x for x in W]+[val(0)]*4
P[6]=P[6]+g; P[19]=P[19]-2*g*Z[13]
def termsum(X,Y,i):return add(x*Y[i-j] for j,x in enumerate(X) if 0<=i-j<len(Y))
def put(name,r,f):
 terms[name]=(r,f)
 return A(f,f'q.{name}','h'+name)
S=[val(1)];B=[val(1)]
for i in range(1,17):
 S.append(put('s'+str(i),7*(P[i]-termsum(S,S,i)),f'(s {i})'))
for i in range(1,9):
 B.append(put('b'+str(i),7*(S[i]-termsum(B,B,i)),f'(b {i})'))
G=lambda i:termsum(S,S,i)-P[i]
L=[]
for i in range(4):
 L.append(put('l'+str(i),G(20+i)-termsum(B,L,i),f'(l {i})'))
E=lambda i:G(20+i)-termsum(B,L,i)
raw=[termsum(B,B,9)-S[9],G(18),G(17),G(19),L[1]-7*B[1]*L[0],E(5)-B[1]*E(4)]
names=['j9','g18','g17','g19','k21','k25']
six=[put(n,r,'(0:F)') for n,r in zip(names,raw)]
M=[A('m'+str(i),'q.m'+str(i),'hm'+str(i))for i in range(6)]
goal=g*g*var('zj',0,'j')*A('(extra T p.z)','(factor T pz)','hx')
total=add(a*b for a,b in zip(M,six))-(g if slice2 else goal)
parts=[]
out=parts.append
out("""import Boxes
namespace MF01.Fibre
set_option maxRecDepth 6000
set_option maxHeartbeats 8000000
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
variable {F : Type*} [Field F]
def extra (T : ℕ) (z : F) := if T=7 then (1+z)*(1+z) else 1
def pz := atom 1 ⟨1,0,0,0,0⟩
def factor (T : ℕ) (z : Cell) :=
  if T=7 then mul (add (atom 1 zero) z) (add (atom 1 zero) z) else atom 1 zero
structure Table where""")
for n in list(terms)+[f'm{i}' for i in range(6)]:out(f'  {n} : Cell')
out('structure Eqns (T : ℕ) (p : Pt F) (s b l : ℕ → F) : Prop where')
for n,(r,f) in terms.items():out(f'  {n} : {r.f}={f}')
out('structure Audit (T j : ℕ) (q : Table) : Prop where')
for n in list(terms)+[f'm{i}' for i in range(6)]:out(f'  a{n} : safe q.{n}=true')
for n,(r,f) in terms.items():
 w=int(n[1:])
 cnt=(w//6+1)*216600 if n[0]!='l' else 866400
 out(f'  r{n} : check {cnt} (add {r.c} (mul (atom 12 zero) q.{n}))=true')
out(f'  final : check 1299600 {total.c}=true')
out("""
theorem Audit.sound [CharP F 13] {T j : ℕ} {q : Table} (h : Audit T j q)
    {p : Pt F} {s b l : ℕ → F} (a : Eqns T p s b l) :
    p.g*p.g*p.z^j*extra T p.z=0 := by""")
for n,x in list(zip(D,[z,c,d,e,g]))+[(f'z{i}',Z[i]) for i in (2,3,13)]+[('zj',var('zj',0,'j'))]:
 out(f'  have h{n} : Rep p {x.c} ({x.f}) := by')
 out(f'    simpa only [ev,pow_zero,pow_one,one_mul,mul_one,Nat.cast_one] using Rep.of_good (Good.mon (p:=p) 1 {x.c[8:-1]})')
out("""  have hx : Rep p (factor T pz) (extra T p.z) := by
    unfold factor extra pz
    split
    · simpa using (((num p 1).sum hz).prod ((num p 1).sum hz))
    · simpa using num p 1""")
for n,(r,f) in terms.items():
 out(f'  have h{n} : Rep p q.{n} {f} := by\n    rw [← a.{n}]\n    simpa only [Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat] using {r.h}.reduce q.{n} h.a{n} h.r{n}')
for i in range(6):out(f'  obtain ⟨m{i},hm{i}⟩ := read p q.m{i} h.am{i}')
out(f'  have he := {total.h}.vanish h.final')
out("""  have hn : (↑(12:ℕ):F) = -1 := by
    apply eq_neg_of_add_eq_zero_left
    rw [← Nat.cast_succ]
    exact CharP.cast_eq_zero F 13
  simpa only [mul_zero,add_zero,Nat.cast_zero,zero_add,hn,neg_one_mul,neg_eq_zero] using he
end MF01.Fibre""")
if __name__=='__main__':
 text='\n'.join(parts)+'\n'
 if slice2:
    text=text.replace('MF01.Fibre','MF01.Fibre.Slice').replace('p.g*p.g*p.z^j*extra T p.z','p.g')
    text=text[:text.index('  have hz2 :')]+text[text.index('  have hs1 :'):]
    text=text.replace('set_option linter.unusedSimpArgs false','set_option linter.unusedSimpArgs false\nset_option linter.unusedVariables false')
 Path('SliceSystem.lean' if slice2 else 'System176.lean').write_text(text,encoding='utf8',newline='\n')
