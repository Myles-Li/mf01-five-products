"""Byte-level provenance of the shipped inputs. Standard library only."""
from hashlib import sha256
from pathlib import Path
import re, struct, sys

HERE = Path(__file__).resolve().parent
def require(ok, why):
    if not ok:
        raise ValueError(why)

def digest(raw):
    return sha256(raw).hexdigest()

def sparse(raw):
    previous = -1
    for word, in struct.iter_unpack('<I',raw):
        index, value = divmod(word,16)
        require(previous < index < 2_000_000 and 0 < value < 13, "bad sparse digit")
        previous = index

def factor_list(roots):
    f = [1]
    for t in roots:
        f = [(a*(1-t)+b)%13 for a,b in zip(f+[0],[0]+f)]
    return bytes(f)

def inventories():
    hashes = {}
    for line in (HERE/'SHA256SUMS').read_text('utf8').splitlines():
        key, name = line.split('  ')
        require(name not in hashes and (HERE/name).resolve().is_relative_to(HERE),name)
        hashes[name] = key
    sources, inputs = [],set()
    for name,key in hashes.items():
        raw = (HERE/name).read_bytes()
        require(key == digest(raw),f"digest mismatch in {name}")
        if name.endswith('.lean'):
            sources.append(raw.decode('utf8'))
        if name.endswith('.spr'):
            sparse(raw)
            inputs.add(name)
        if name.endswith('.vec'):
            require(len(raw)<=20_000 and max(raw,default=0)<13,name)
            inputs.add(name)
    declared = re.findall(r'(?:sparse|dense)% "(work/[A-Za-z0-9_]+\.(?:spr|vec))"','\n'.join(sources))
    require(len(inputs)==524 and set(declared)==inputs and len(sources)==34,"inventory mismatch")
    print(f"Matched {len(hashes)} hashes, {len(sources)} Lean files, {len(inputs)} witness files.")

def source_checks(base):
    src = (base/'agent_cross/q4/final.coeff').read_bytes()
    require(digest(src)=='f4c30abbfc0bbcce5fc62006997a3c1e1b950f8d3a6d3da1ebe2fe23ec71ba81',"unexpected v1.1 source")
    require(len(src)==31160*12 and max(src)<13,"unexpected coefficient layout")
    blocks = [src[i:i+31160].rstrip(b'\0') for i in range(0,len(src),31160)]
    text = (HERE/'Denominators.lean').read_text('utf8')
    data = (HERE/'Data176.lean').read_text('utf8')
    def coefficients(name):
        s = re.search(r'^def '+name+r' : List ℕ := \[([0-9, ]+)\]$',text,re.M)
        require(s is not None,name)
        return bytes(map(int,s[1].split(',')))
    def vec(name):
        require(f'def {name} : ℕ := dense% "work/{name}.vec"' in data,name)
        return (HERE/'work'/(name+'.vec')).read_bytes()
    require(vec('baseRow')==blocks[0],"d0")
    for i in range(5):
        require(coefficients(f'H{i}')==blocks[i+2],f'H{i}')
        require(vec(f'right{i}')==blocks[i+7],f'C{i}')
    for i in range(6):
        roots=coefficients(f'roots{i}')
        require(set(roots)<={0,2,7,8,9,10,12} and
                coefficients(f'H{i}')==factor_list(roots),f"factorization {i}")
    E = factor_list([0]*17+[2]*17+[7]*2+[8]*3+[9]*13+[10]*33+[12]*22)
    require(E==coefficients('H5'),"exceptional factor")
    m = vec('modulus')
    require(len(m)==19053,"degree of m")
    d0 = [0]*(len(m)+len(E)-1)
    for i,a in enumerate(E):
        for j,b in enumerate(m):
            d0[i+j] += a*b
    require(bytes(t%13 for t in d0)==blocks[0],"d0 != E m")
    print("Matched all 11 used v1.1 blocks, shifted factors, and d0 = E m.")

if __name__=='__main__':
    inventories()
    if len(sys.argv)>1:
        source_checks(Path(sys.argv[1]))
    print("Byte checks only. Run check.sh for the Lean theorems.")
