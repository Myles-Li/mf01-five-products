"""Quadratic-quotient score 170, delta2 and C are units at any valid last gate.
Run from MF-01 and preserve assertions. See ISO170.md for the partial producer.
"""
from pathlib import Path
from hashlib import sha256
import sys,subprocess
here=Path(__file__).resolve().parent
sys.path.insert(0,str(here.parent))
from agent_five.four170_gate import pencil
from agent_five.cut170 import psi
from verify_ordinary27_zero import data_gen,wt,write13
from ordinary27_columns import cases
from flint import nmod_mpoly_ctx
if not __debug__:raise RuntimeError("enable assertions")

def inputs():
 X,f0,f1,delta,d2,d3,H1,N=pencil()
 A,B,C,D,H,Z,K,Y=f0
 base=cases(3,'quad_high')
 T,F,L,j,eta,q,P=data_gen(3)
 assert len(base)==23 and base[:7]==list(F.values())+[L[0]]
 assert X==list(F.values()) and d2==j[1]-P[1]*j[0] and K==2*B-P[1]*A/8
 assert any(psi==i*base[7] for i in range(1,13))
 return base+[d2,C]

def identities():
 S=nmod_mpoly_ctx.get(('h','j1','d2','d3','C','D','m','u','A','K','e1','w'),13)
 h,j1,d2,d3,C,D,m,u,A,K,e1,w=S.gens()
 j2=u*j1+d2;j3=m*j1+d3
 e2=u*e1+h*C;e3=m*e1+h*D
 phi=j1*e2-j2*e1
 nxt=4*C**2*d3-4*C*D*d2+A*K*d2**2
 assert h*C*j1-d2*e1==phi
 assert h*C*j2-d2*e2==u*phi
 assert 4*(h*C)**2*j3-4*h*C*d2*e3+h**2*A*K*d2**2==h**2*nxt+4*m*h*C*phi
 print("Last-gate identities OK")

def normalized_gate():
 # Factor list for use with cut170.normalized(), without expanding weight 57.
 from agent_five.cut170 import normalized
 ee,rows=normalized()
 _,f0,_,delta,d2,d3,_,_=pencil()
 A,B,C,D,H,Z,K,Y=f0
 T,F,L,j,eta,q,P=data_gen(3)
 z,a,b,c,d,e,g=T.gens()
 vv=(z,a,b,c,d,ee,g)
 def sub(p):return p.compose(*vv)
 nz=[sub(d2),sub(C)]
 j1,j2,E1,E2,A,K,D,d3,delta=map(sub,[j[0],j[1],eta[0],eta[1],A,K,D,d3,delta])
 d2,C=nz
 phi=[(1,j1,E2),(-1,j2,E1)]
 nxt=[(4,C,C,d3),(-4,C,D,d2),(1,A,K,d2,d2)]
 return ee,rows,nz,phi,nxt,(g*z*z*C,delta*d2)

def check(phase=None,cross=False):
 p=here/'iso_170_2.txt'
 write13(p,inputs(),wt)
 low=here/'lower170.txt'
 def digest(q):
  return sha256(q.read_bytes().replace(b'\r\n',b'\n')).hexdigest()
 assert digest(p)=='1780fffd7a32f949e40598ee9c9a61c79d3bb2081cf63d330b8457209ad24f3a'
 tag='part170'+('cross' if cross else '')
 logs=here/('iso_170_2_n38_'+tag+'.log')
 if phase=='produce':
  out=subprocess.check_output(['agent_five/'+tag+'.exe',str(p),'6','38','1','123456','1','eg:0'],text=True)
  logs.write_text(out,encoding='utf8')
 head=logs.read_text(encoding='utf-8-sig').splitlines()
 assert head[-2:]==['partial 38 columns 6479 rank 3699 primitive 277 first 23',
                    'exported 302 rows; no contradiction claimed']
 assert digest(low)=='d7d050a69debf4723916a5df94a774da33ad8629ff748ad9bb6a735a02748aee'
 print(tag,'input and lower rows verified')
 exe='downcross13'if cross else'down13'
 tail=here/('lower170_n28_'+exe+'.log')
 if phase=='finish':
  out=subprocess.check_output(['tmp/'+exe+'.exe',str(low),'6','28','1','123456','2','eg:00'],text=True)
  tail.write_text(out,encoding='utf8')
 lines=tail.read_text(encoding='utf-8-sig').splitlines()
 assert lines[-1]=='zero monomial exponents z,e,g 0 0 1'
 print(exe,lines[-1])

if __name__=='__main__':
 identities()
 check('produce' if '--produce' in sys.argv else 'finish' if '--finish' in sys.argv else None,'--cross' in sys.argv)

