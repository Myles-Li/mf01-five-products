"""Both triple roots. First two layers in the expansion about the two centers."""
from quartic_local13 import *
T=nmod_mpoly_ctx.get(('x',),13);x,=T.gens();o=x*0;I=o+1
Y=x*x-1;S=Y**8;B=Y**4;M=Y**3
def col(f):
 G=f%S;L=G//B
 E=G%B;Q=(L*L)%B
 return [int(g[k,])for g,k in [(G,15),(G,14),(G,13),(L,3),(E,7),(L,4),(L,2),(L,1),(E,6),(E,5),(E,3)]]
P=lambda a,i:S**2//(x-a)**i
K=sum(-comb(13,i)//13*(-1)**(13-i)*x**(2*i)for i in range(1,13))*M
C={i:col(P(1,i))for i in range(9,14)}
C.update({-i:col(P(-1,i))for i in range(9,14)})
C[0]=col(x**13);C[1]=col(K)
from flint import nmod_mat

if not __debug__:raise RuntimeError('enable assertions')
def rank_test():
    # Column +13 can stand for x^13 M in the five rows; M has degree six.
    T=nmod_mat([C[i][:5]for i in (9,-9,10,-10,13,0)],13).transpose()
    q=nmod_mat(6,1,[8,5,1,1,0,0],13)
    assert T.rank()==5 and not any(int(x)for x in (T*q).entries())
    H=nmod_mat([C[i][:5]for i in (9,-9,13,0)],13)
    assert H.rank()==4 and C[1][:5]==[0,3,0,0,0]
    assert not any((C[1][i]-2*C[-9][i]+2*C[9][i])%13 for i in range(5))
    print("first layers",T,"mixed column",C[1][:5])
def polar():
    R=nmod_mpoly_ctx.get(('a','b','c'),13)
    a,b,c=R.gens();o=0*a;I=o+1
    W=[I,3*a,3*a*a+b,a**3+a*b+c]
    h=[I];u=[I]
    for i in range(1,11):
        h.append(((W[i]if i<=3 else o)-conv(h,h,i))/2)
        u.append((h[i]-conv(u,u,i))/2)
    D=b**3+10*c*c
    assert h[9]==10*c*D and h[10]==3*(a*c+7*b*b)*D
    assert u[5]==-b*c and u[6]==a*b*c+3*b**3+6*c*c
    assert -4*D==-4*b**3-27*c*c
    assert (8*8-10*9)%13==0 and (5*8-10*4)%13==0
    assert (-9+6)%13==10 and (-4-6)%13==3
    print("two local root expansions checked")
if __name__=="__main__":rank_test();polar()

