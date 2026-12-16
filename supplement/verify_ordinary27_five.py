"""Exclusion of r=n=0, beyond the abstract proof by two orientations."""
from pathlib import Path
import argparse,subprocess
from math import comb
from flint import nmod_mpoly_ctx
from verify_ordinary27_zero import data_gen,wt,write13
if not __debug__:raise RuntimeError("enable assertions")

def direct(T,k):
 # Construct the first 26 coefficients from the characteristic 13 split.
 z,a,b,c,d,e,g=T.gens()
 Q=[z**0,a,b,c,d,e]
 W=[sum((Q[i]*comb(1+k,n-i)*(-z)**(n-i)
         for i in range(6)if 0<=n-i<=1+k),0*z)for n in range(26)]
 W[6]+=g
 P=[x if n<13 else x-z**13*W[n-13]for n,x in enumerate(W)]
 P[19]-=g*z**13
 def multiply(x,y,cap):
  o=[0*z for _ in range(cap+1)]
  for i,u in enumerate(x):
   for j,v in enumerate(y):
    if i+j<=cap:o[i+j]+=u*v
  return o
 def power(x,n,cap):
  v=[z**0]
  for i in range(n):v=multiply(v,x,cap)
  return v
 # 2*7=1+13, H=W^(1/2) only when P=W; use P^7/P^(13/2) below degree 17, 4*10=1+3*13. The latter exponent applies below degree 13.
 H=power(P,7,16)
 for i in range(13,17):H[i]-=P[1]**13*H[i-13]/2
 C=power(W,10,11)
 G=[u-v for u,v in zip(multiply(H,H,25),P)]
 L=[]
 for i in range(4):
  L.append(G[i+20]-sum(C[i-j]*L[j]for j in range(i)))
 E=[G[n]-sum(C[n-20-j]*L[j]for j in range(4))for n in (24,25)]
 n=-2*(C[11]+(C[1]-W[1])*C[10]+(C[2]-W[1]*C[1])*C[9])
 return [-2*C[9],*G[17:20],L[1]-C[1]*L[0]/2,E[1]-C[1]*E[0],L[0],n]

def check(k,mode):
 T,F,L,J,E,q,P=data_gen(k)
 eq=list(F.values())+[L[0],J[1]-P[1]*J[0]]
 assert direct(T,k)==eq
 if k==1:
  point=(1,7,5,2,1,6,2)
  assert not any(f(*point)for f in eq[:-1]) and int(eq[-1](*point))==6
  print("k 1: previous quadratic classification gives n=6")
  return
 path='tmp/five_n_r_'+str(k)+'.txt'
 ref=Path(path).read_bytes()if Path(path).exists()else None
 write13(path,eq,wt)
 assert ref is None or ref==Path(path).read_bytes()
 print("dual generation and agreement",k,flush=True)
 if mode=="input":return
 exe='downcross13' if mode=='cross' else 'down13'
 args=['tmp/'+exe+'.exe',path,'6','38','1','123456','7','eg:0605600']
 lines=subprocess.check_output(args,text=True).splitlines()
 print(k,exe,*[s for s in lines if s.startswith("pass ")],lines[-1],sep="\n",flush=True)
 assert lines[-1]=='zero monomial exponents z,e,g '+str(19 if k==2 else 23)+' 0 1'
 Path(f"tmp/five_n_r_{k}_{exe}.log").write_text("\n".join(lines)+"\n",encoding="ascii")
if __name__=="__main__":
 parser=argparse.ArgumentParser()
 parser.add_argument("mode",choices=["input","cross","main"],default="input",nargs="?")
 for k in (1,2,3):check(k,parser.parse_args().mode)

