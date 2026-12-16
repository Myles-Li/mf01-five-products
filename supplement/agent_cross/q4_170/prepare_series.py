"""Score-170 changes to the 176 solver. p=a-z, q=b, shift s=T-6."""
from pathlib import Path
base=Path(__file__).resolve().parent
src=base.parent/'q4'
def get(name):
 s=(src/name).read_text(encoding='utf-8-sig')
 for a,b in [('agent_cross/q4/','agent_cross/q4_170/'),('2098','2046'),('path_1.txt','path_6.txt'),('62320','59534'),('31151','29758'),('31152','29759'),('31159','29766'),('31160','29767'),('31188','29795'),('31189','29796'),('T=1+s','T=6+s'),('B(1)','B(6)')]:s=s.replace(a,b)
 return s
for n in ['present.cpp','polymat.cpp','trial.cpp','small.cpp','exec4.py']:(base/n).write_text(get(n))
s=get('series.cpp')
s=s.replace('for(int i=0;i<d;++i)for(int j=d-1;j>=i;--j)','for(int pass=0;pass<6;pass++)for(int i=0;i<d;++i)for(int j=d-1;j>=i;--j)')
(base/'series.cpp').write_text(s)
s=get('checkall.cpp').replace('colpad=2112','colpad=2048')
s=s.replace('        Matrix M0(75);','''        for(int j=0;j<=kmax;j++)for(int i=0;i<=j;i++)
            for(int k=0;k<j-i;k++)binom[j][i]=binom[j][i]*6%13;
        Matrix M0(75);''')
(base/'checkall.cpp').write_text(s)
s=get('solve.py').replace('a=1+2*z','a=1+z').replace('b=1+X+3*z*z%m','b=6+X')
s=s.replace('range(16):Y.append','range(17):Y.append').replace('comb(16,i)','comb(17,i)')
s=s.replace("show('unresolved factors from coordinate denominators',E)","""show('unresolved factors from coordinate denominators',E)
 print('T values',sorted(((int(a)+6)%13,k)for a,k in E.roots()),flush=True)""")
(base/'solve.py').write_text(s)
s=get('read.py').replace("at(rows,cols,Y,1,1);print('det',M.det(),flush=True);assert M.det()==5","at(rows,cols,Y,1,6);print('det',M.det(),flush=True);assert M.det()==4")
s=s.replace('if i!=1','if i!=6')
(base/'read.py').write_text(s)
s=get('terminal.py').replace('a=1+2*z;b=1+s+3*pow(z,2,m)','a=1+z;b=6+s').replace('power([one,-z],3,3),8','power([one,-z],4,4),9').replace('W+[zero]*4','W+[zero]*3').replace('for f in W]+[zero]*11','for f in W]+[zero]*10')
s=s[:s.index('assert d0.degree()')]+'''assert d0 and d0.leading_coefficient()==1
m=d0
for h in H:
 while (a:=h.gcd(m)).degree()>0:m=m//a
E=d0//m
assert m*E==d0 and m.gcd(E)==1 and m.degree()>0
roots=sorted(((int(a)+6)%13,k)for a,k in E.roots())
print('T roots and exponents',roots,flush=True)
assert sum(k for a,k in roots)==E.degree()
'''+s[s.index('assert all(h.gcd'):]
s=s[:s.index('assert D.gcd(m)')]+s[s.index('h=h.gcd(D)'):]
s=s.replace('outside the seven recorded F13 elements','outside the listed F13 elements')
(base/'terminal.py').write_text(s)
