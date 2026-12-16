from columns168 import *
def high_rows():
    R,W,H,G,j,high,M,aa=columns(True)
    a,b,c,d,f,h,v,u,g=R.gens()
    B=root(H,8)
    L=[G[20],a*G[20]/4]
    for k in (2,3):L.append(G[k+20]-conv(B,L,k))
    E=[G[i+20]-conv(B,L,i)for i in (4,5)]
    high.append(E[1]-B[1]*E[0])
    assert j[2].derivative('u')==0*a+7
    return R,high,j,L
if __name__=='__main__':
    R,F,J,L=high_rows()
    write13('tmp/j168.in',F+J,weights)
    write13('tmp/j2168.in',F+J[:2],weights)

    import subprocess
    q=subprocess.run(['tmp/uvg168.exe','tmp/j168.in','8','38','1','234567dj','3','uv:868'],
          text=True,capture_output=True,check=True,creationflags=getattr(subprocess,'BELOW_NORMAL_PRIORITY_CLASS',0))
    assert q.stdout.strip().endswith('variable 8 unit at weight 38')
    print(q.stdout)

