"""Replay the two boundaries of the degree-two final quotient chart."""
from quad168_test import run
if not __debug__:raise RuntimeError('enable assertions')
for name,zero,order,target in [('flat',0,'338',38),('both0',0,'338',38),('rank',1,'3838',19)]:
    check=run(name,zero,38,order,'g','tmp/quad168_'+name+'.in')
    assert not check.returncode
    assert check.stdout.strip().endswith(f'variable 8 unit at weight {target}')
print('All three contradictions checked')
