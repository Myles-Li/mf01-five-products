"""Prepare 180 dimensions for the 176 series discovery and the independent all-column verifier."""
from makecompact import base,src,execute
import sys
if not __debug__:raise RuntimeError('enable assertions')
def adapt():
    for name,new in [('series.cpp','series180.cpp'),('solve.py','solve180.py'),('checkall.cpp','all180.cpp')]:
        s=(src/name).read_text(encoding='utf8')
        s=s.replace('#include "polymat.cpp"','#include "poly180.cpp"')
        if name=='series.cpp':
            s=s.replace('n=2098','n=1946').replace('62320','53294')
        if name=='checkall.cpp':
            s=s.replace('n=2098,M=2342,pad=2368,colpad=2112','n=1946,M=2373,pad=2400,colpad=1952')
            s=s.replace('31188','26675').replace('31151','26638').replace('31160','26647').replace('2342','2373')
        if name=='solve.py':
            s=s.replace('2098','1946').replace('31159','26646').replace('31151','26638').replace('62320','53294').replace('31189','26676')
            s=s.replace('31152','26639').replace('31188','26675')
            s=s.replace('range(16):Y.append','range(15):Y.append').replace('comb(16,i)*y','comb(15,i)*y')
        assert '2098'not in s and '62320'not in s
        (base/new).write_text(s,encoding='utf8')
if __name__=='__main__':
    if sys.argv[1:]==['prepare']:adapt()
    elif sys.argv[1:]==['generate']:execute('series180','53294',limit=260,seconds=2100)
    elif sys.argv[1:]==['verify']:execute('all180',limit=260,seconds=1700)
    else:raise ValueError(sys.argv[1:])
