"""Build the independent, one-variable terminal witness. No search matrices needed."""
from build import base,work
from general import rows
from system import terms
from flint import nmod_poly,ctx
from pathlib import Path
import ast,re,hashlib
ctx.threads=1
assert __debug__
def poly(x):return nmod_poly([x],13)
source=(base/'agent_cross/q4/final.coeff').read_bytes()
assert hashlib.sha256(source).hexdigest()=='f4c30abbfc0bbcce5fc62006997a3c1e1b950f8d3a6d3da1ebe2fe23ec71ba81'
D,_,*data=[nmod_poly(list(source[31160*i:31160*(i+1)]),13)for i in range(12)]
H=data[:5]; C=data[5:]
s=nmod_poly([0,1],13)
E=poly(1)
for t,k in zip([0,2,7,8,9,10,12],[17,17,2,3,13,33,22]):E*=(s+1-t)**k
m,rem=divmod(D,E)
assert not rem and m.degree()==19052 and E.gcd(m)==1
R=[]
for i,h in enumerate(H):
 k,v,_=h.xgcd(m)
 assert k==1
 R.append(v*C[i]%m)
assert all(not (u*v-w)%m for u,v,w in zip(R,H,C))
header="""namespace MF01.Fibre.Uni
set_option maxHeartbeats 40000000
set_option maxRecDepth 8000
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
variable {F : Type*} [Field F] [CharP F 13]
"""
defs=['import Rich\nimport Dense\n'+header]
proof=['import Data176\nimport General\n'+header]
forms=[]
codes={}
checks=[]
def put(p,name=None):
 raw=bytes(map(int,p.coeffs()))
 assert len(raw)<=20000
 if name is None and raw in codes:return codes[raw]
 name=name or 'w'+str(len(codes))
 path=work/(name+'.vec')
 path.write_bytes(raw)
 defs.append(f'def {name} : ℕ := dense% "{path.as_posix()}"')
 defs.append(f'theorem ok_{name} : ok {name}=true := by decide +kernel')
 codes[raw]=name
 return name
def gate(expr):
 n='link'+str(len(checks))
 checks.append(f'theorem {n} : {expr}=true := by decide +kernel')
 return n
class V:
 def __init__(self,p,k,c,h,f):
    self.p,self.k,self.c,self.h,self.f=p,k,c,h,f
 def op(a,b,t):
    assert t in '+*'
    if t=='*':
        if a.k*b.k>=2**49 and a.k>300000:a=a.cut()
        if a.k*b.k>=2**49 and b.k>300000:b=b.cut()
        k=a.k*b.k;p=a.p*b.p;fn='mul'
    else:
        k=a.k+b.k;p=a.p+b.p;fn='add'
    assert k<2**54
    return V(p,k,f'({a.c}{t}{b.c})',f'({a.h}.{fn} {b.h})',f'({a.f}{t}{b.f})')
 def __mul__(a,b):return a.op(b,'*')
 def __add__(a,b):return a.op(b,'+')
 def cut(a,lab=None):
    q,r=divmod(a.p,m)
    q=put(-q);rv=put(r)
    ck=gate(f'congrTest {a.k} {a.c} modulus {q} {rv}')
    name='t'+str(len(forms))
    f=lab[0] if lab else a.f
    reason=f'    rw [← h.{lab[1]}]\n' if lab else ''
    forms.append(f'  have {name} : U x 300000 {rv} {f} := by\n'+reason+f'    exact {a.h}.reduced hm ok_{q} ok_{rv} {ck}')
    return V(r,300000,rv,name,f)
 def same(a,b):
    q,r=divmod(a.p-b.p,m)
    assert not r
    q=put(-q)
    ck=gate(f'test ({a.k}+300000*300000+12*{b.k}) ({a.c}+{q}*modulus+12*{b.c})')
    return f'{a.h}.eqMod {b.h} hm ok_{q} {ck}'
def literal(n):
 return V(poly(n),n,str(n),f'(c{n} x)',str(n))
def given(p,code):
 return V(p,300000,code,f'(Uni.read x {code} ok_{code})',f'(val x {code})')
def short(i):
 return V((H+[E])[i],sum(map(int,(H+[E])[i].coeffs())),f'(pack H{i})',f'(U.horner x H{i})',f'(horner x H{i})')
def solve(expr):
 text=re.sub(r'\(([sbl]) (\d+)\)',r'\1\2',expr.f.replace('(↑T : F)','T').replace('p.','').replace('^','**'))
 def recur(n):
    if isinstance(n,ast.Name):return env[n.id]
    if isinstance(n,ast.Constant):return literal(n.value)
    assert isinstance(n,ast.BinOp)
    l=recur(n.left)
    if isinstance(n.op,ast.Pow):
        k=n.right.value
        if k not in powers:
            a=powers[k//2] if k//2 in powers else l
            tmp=l
            for i in range(2,k+1):
                if i not in powers:
                    r=powers[i//2]*powers[(i+1)//2]
                    powers[i]=r.cut()
                    forms.append(f'  have z{i} : U x 300000 {powers[i].c} (p.z^{i}) := by\n    rw [show p.z^{i}=p.z^{i//2}*p.z^{(i+1)//2} by ring]\n    simpa only [pow_one] using {powers[i].h}')
                    powers[i].h='z'+str(i)
                    powers[i].f=f'(p.z^{i})'
        return powers[k]
    assert isinstance(n.op,(ast.Mult,ast.Add))
    return l.op(recur(n.right),'*' if isinstance(n.op,ast.Mult) else '+')
 return recur(ast.parse(text,mode='eval').body)

put(m,'modulus')
put(D,'baseRow')
for i,v in enumerate(C):put(v,'right'+str(i))
for i in [0,1,2,3,7,12]:
 defs.append(f'lemma c{i} (x : F) : U x {i} {i} {i} := by simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one] using U.const x {i}')
defs.append("""def Recovered (T : F) (p : Pt F) : Prop :=
  let x := T-1
  val x baseRow=0 ∧
  horner x H0*p.z=val x right0 ∧ horner x H1*p.c=val x right1 ∧
  horner x H2*p.d=val x right2 ∧ horner x H3*p.e=val x right3 ∧ horner x H4*p.g=val x right4
""")
proof.append("""theorem terminal {T : F} {p : Pt F} {s b l : ℕ → F} {u v : F}
    (reg : Regular T) (packets : Recovered T p)
    (hg : p.g≠0) (h : General.Eqns T p s b l)
    (hu : u≠0 ∨ v≠0) (last : General.Last s b l u v) : False := by
  let x := T-1
  obtain ⟨n0,n1,n2,n3,n4,n5⟩ := reg
  obtain ⟨hb,h0,h1,h2,h3,h4⟩ := packets""")
ck=gate('test (mass H5*300000+12*300000) (pack H5*modulus+12*baseRow)')
forms.append(f"""  have he := ((U.horner x H5).mul (Uni.read x modulus ok_modulus)).same (Uni.read x baseRow ok_baseRow) {ck}
  have hzero : val x modulus=0 := (mul_eq_zero.mp (he.trans hb)).resolve_left n5
  have hm : U x 300000 modulus 0 := by
    simpa only [hzero] using Uni.read x modulus ok_modulus
  have ht : U x 2 (B+1) T := by
    simpa only [show x+1=T by unfold x; ring] using (U.arg x).add (c1 x)""")
env={'T':V(s+1,2,'(B+1)','ht','T')}
for i,k in enumerate('zcdeg'):
 coord=given(R[i],put(R[i]))
 rel=(short(i)*coord).same(given(C[i],'right'+str(i)))
 forms.append(f"""  have p{k} : U x 300000 {coord.c} p.{k} := by
    have he := {rel}
    have hv : p.{k}=val x {coord.c} := mul_left_cancel₀ n{i} (h{i}.trans he.symm)
    rw [hv]
    exact {coord.h}""")
 env[k]=V(R[i],300000,coord.c,'p'+k,'p.'+k)
powers={1:env['z']}
for n,(r,f) in list(terms.items())[:28]:
 env[n]=solve(r).cut((f,n))
mat=[[solve(c).cut() for c in row]for row in rows]
# Cofactors in two rows of the adjugate. Only g times the identity is needed.
def cof(i,j):
 a,b=[k for k in range(3)if k!=i]
 c,d=[k for k in range(3)if k!=j]
 x=mat[a][c].p*mat[b][d].p-mat[b][c].p*mat[a][d].p
 return (-x if (i+j)%2 else x)%m
det=sum(mat[i][0].p*cof(i,0) for i in range(3))%m
div,inv,_=det.xgcd(m)
print('det gcd degree',div.degree(),flush=True)
assert div.degree()==6
factor,r=divmod(env['g'].p,div)
assert not r
factor=inv*factor%m
for col in (0,2):
 multipliers=[factor*cof(i,col)%m for i in range(3)]
 mm=[given(f,put(f)) for f in multipliers]
 links=[]
 for j in range(3):
    a,b,c=[mm[i]*mat[i][j] for i in range(3)]
    links.append((a+b+c).same(env['g'] if col==j else literal(0)))
 var='u' if col==0 else 'v'
 forms.append(f"""  have no{var} : {var}=0 := by
    have he := rows last.r0 last.r1 last.r2
      ({links[0]})
      ({links[1]})
      ({links[2]})
    simp only [zero_mul,mul_zero,add_zero,zero_add,mul_eq_zero,hg,false_or] at he
    exact eq_zero_of_pow_eq_zero he""")
proof+=forms+['  exact hu.elim (· nou) (· nov)','\n#print axioms terminal','end MF01.Fibre.Uni']
defs+=checks+['end MF01.Fibre.Uni']
for name,lines in [('Data176',defs),('Terminal',proof)]:
 Path(name+'.lean').write_text('\n'.join(lines)+'\n',encoding='utf8',newline='\n')
print('modular checks',len(checks),'polynomials',len(codes),'bytes',sum(map(len,codes)))
