from verify_ordinary27_zero import *
import subprocess
T=nmod_mpoly_ctx.get(tuple('zabcdeg'),13)
z,*U=T.gens()
eq=[u-z**w for u,w in zip(U,wt[1:])]+[z**26-z**20*U[-1]]
write13('tmp/read_column.txt',eq,wt)
for exe in ('down13','pair13','downcross13'):
 r=subprocess.check_output(['tmp/'+exe+'.exe','tmp/read_column.txt','6','26','1','123456','1','eg:6'],text=True).splitlines()
 assert 'point at weight 26 1 1 1 1 1 1' in r
 print(exe,r[-4])

