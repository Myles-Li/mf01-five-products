from odd169 import *
from agent_gate.double169 import even_pair
def analyze():
 T=nmod_mpoly_ctx.get(('a','b','c','s'),13)
 t,s,z,u=T.gens()
 (j,e,q,r,l,c),R=universal(t+2*s,s*s+2*t*s,t*s*s,u)
 A,B,C=even_pair(t,s)
 assert c==C and e==(t+1)**13
 out=[e*A*(A*x-y*B)-(2*B-c*A)*(B*w-A*v)for x,y,w,v in zip(R[13],R[12],R[8],R[9])]
 H=[*R[:6],out]
 rows=[[row[i]for i in (0,1,5,2,6)]+[row[3]+(s+1)*row[4]/4]for row in H]
 P=det([row[:5]for row in rows[:5]])
 def val(f):return int(f(-5,-1,0,0))
 print('pivot',val(P),'A,B',val(A),val(B))
 G=[det(rows[:5]+[r])for r in rows[5:]]
 mat=[[val(f),val(f.derivative(0)),val(f.derivative(1))]for f in G]
 assert (val(P),val(A),val(B))==(2,12,9) and mat==[[0,7,11],[0,2,11]]
 print('matrix',mat,'det',(mat[0][1]*mat[1][2]-mat[0][2]*mat[1][1])%13)
if __name__=='__main__':analyze()

