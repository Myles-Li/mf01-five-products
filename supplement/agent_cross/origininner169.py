from zerocenter169 import *
def linear():
 b,c,d,e,f,h=nmod_mpoly_ctx.get(('b','c','d','e','f','h'),13).gens()
 p=[1+0*b,b*0,b,c,d,e,f];P=p+[0*b]*6+[h*x for x in p]+[0*b]*12
 F,L,J,E,Q=forms(P)
 V={**F,20:L[0],22:L[2],23:L[3],11:J[1],13:J[2]-c*J[0]}
 V['q2']=2*L[3]-c*L[0]/4
 V['q3']=c*(-7)*L[2]/4-(e/4-7*b*c/16)*L[0]
 at0=lambda g:g.subs({'c':0,'e':0,'h':0})
 W={k:[at0(v.derivative(i))for i in [1,3,5]]for k,v in V.items()}
 A={k:at0(v) for k,v in V.items()}
 return (b,d,f),W,A
def proof(B,flag=0):
 (b,d,f),W,A=linear()
 K=[9,17,21]+(['q2']if flag==0 else [11,13]if flag==1 else [])
 G=gb([a.subs({'b':B})for a in [A[18]]+list(minors([W[k]for k in K]))])
 print('case',B,flag,len(G))
 print('pure',[(t,g.factor())for t,g in G if not t[2]or not t[4]])
if __name__=='__main__':
 for B in (0,1):
  for flag in (0,1):proof(B,flag)
