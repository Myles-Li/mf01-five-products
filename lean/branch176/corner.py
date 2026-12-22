"""At T=7, z=-1, force c,d,e,g separately by four new identities."""
from build import *
from flint import nmod_mat
import system as gen
def mons(w):
    for i in range(w//3+1):
        for j in range((w-3*i)//5+1):
            for k in range((w-3*i-5*j)//4+1):
                for l in range((w-3*i-5*j-4*k)//6+1):
                    yield i,0,j,k,l
def find(six,w=46):
    index={x:i for i,x in enumerate(mons(w))}
    rows=[(i,k) for i,j in enumerate([9,18,17,19,21,25])for k in mons(w-j)]
    goals=[g*x for x in (t-1,d-9,L-6,g-8)]
    A=nmod_mat(len(rows)+len(goals),len(index),13)
    for ii,(i,k) in enumerate(rows):
        for p,a in six[i].to_dict().items():
            A[ii,index[tuple(u+v for u,v in zip(k,p))]]=int(a)
    for i,f in enumerate(goals):
        for p,a in f.to_dict().items():A[len(rows)+i,index[p]]=int(a)
    W,rank=A.transpose().nullspace()
    result=[]
    for i,goal in enumerate(goals):
        h=next(h for h in range(rank) if W[len(rows)+i,h] and
            all(j==i or not W[len(rows)+j,h] for j in range(len(goals))))
        co=[{} for _ in six]
        for ii,(j,k) in enumerate(rows):
            v=int(-W[ii,h]/W[len(rows)+i,h])
            if v: co[j][k]=v
        M=[R.from_dict(x) for x in co]
        assert sum(a*b for a,b in zip(M,six))==goal
        print('corner',i,'weight',w,'terms',sum(map(len,M)),'identity OK')
        result+=M
    return result

def generate():
    data=[x.subs({'z':12}) for x in convert(7)[:34]]
    data+=find(data[-6:])
    pk=[pack(work/f'corner{i}.bin',x) for i,x in enumerate(data)]
    text='\n'.join(gen.parts)
    h='import System176\nimport Sparse\nnamespace MF01.Fibre\nset_option maxHeartbeats 15000000\nset_option maxRecDepth 8000\nset_option linter.unusedSimpArgs false\nvariable {F : Type*} [Field F]\n'
    head='structure CornerTable where\n'+'\n'.join('  '+n+' : Cell' for n in list(gen.terms)+['m'+str(i) for i in range(24)])+'\n'
    params=text[text.index('structure Audit'):text.index('  final :')].replace('Audit (T j : ℕ) (q : Table)','CornerAudit (T : ℕ) (q : CornerTable)')
    params=params.replace('  rs1 :',''.join(f'  am{i} : safe q.m{i}=true\n'for i in range(6,24))+'  rs1 :')
    pf=text[text.index('  have hz :'):text.index('  have hx :')]+text[text.index('  have hs1 :'):text.index('  obtain ⟨m0')]
    pf=pf[:pf.index('  have hzj :')]+pf[pf.index('  have hs1 :'):]
    for k in (1,2,3,13):
        for_tag='hz' if k==1 else 'hz'+str(k)
        num=12 if k%2 else 1
        old='(atom 1 ⟨'+str(k)+',0,0,0,0⟩)'
        params=params.replace(old,f'(atom {num} zero)')
        start=pf.index('  have '+for_tag+' :')
        end=pf.index('  have ',start+5)
        pf=pf[:start]+pf[start:pf.index(' := by',start)].replace(old,f'(atom {num} zero)')+' := by\n    simpa [hz0,neg12c,show (-1:F)^3= -1 by ring,show (-1:F)^13= -1 by ring] using num p '+str(num)+'\n'+pf[end:]
    res=[]
    for i,(x,j) in enumerate(zip([gen.c,gen.d,gen.e,gen.g],[1,9,6,8])):
        M=[gen.A('m'+str(k),'q.m'+str(k),'hm'+str(k))for k in range(6*i,6*i+6)]
        total=gen.add(a*b for a,b in zip(M,gen.six))-gen.g*(x-j)
        params+=f'  result{i} : check 1732800 {total.c}=true\n'
        res.append(f"""  · have he := {total.h}.vanish h.result{i}
    simp only [Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat,mul_zero,add_zero,zero_add,neg12c,
      neg_one_mul,neg_eq_zero,← sub_eq_add_neg,mul_eq_zero,hg0,false_or,sub_eq_zero] at he
    exact sub_eq_zero.mp ((mul_eq_zero.mp he.symm).resolve_left hg0)""")
    pf='''theorem CornerAudit.force [CharP F 13] {T : ℕ} {q : CornerTable}
    (h : CornerAudit T q) {p : Pt F} {s b l : ℕ → F} (a : Eqns T p s b l)
    (hz0 : p.z= -1) (hg0 : p.g≠0) :
    p.c=1 ∧ p.d=9 ∧ p.e=6 ∧ p.g=8 := by
  have neg12c : (12:F) = -1 := by
    have hz := CharP.cast_eq_zero F 13
    apply eq_neg_of_add_eq_zero_left
    norm_num at hz ⊢
    exact hz
'''+pf
    pf+=''.join(f'  obtain ⟨m{i},hm{i}⟩ := read p q.m{i} h.am{i}\n' for i in range(24))
    pf+='  refine ⟨?_,?_,?_,?_⟩\n'+'\n'.join(res)+'\n'
    Path('Corner.lean').write_text(h+head+params+'\n'+pf+'end MF01.Fibre\n',encoding='utf8',newline='\n')
    h='import Corner\n'+h
    decl='def cornerData : CornerTable := ⟨\n  '+',\n  '.join(pk)+'''⟩
theorem cornerChecked : CornerAudit 7 cornerData := by
  constructor <;> decide +kernel
#print axioms cornerChecked
end MF01.Fibre
'''
    Path('Point7.lean').write_text(h+decl,encoding='utf8',newline='\n')
if __name__=='__main__':generate()
