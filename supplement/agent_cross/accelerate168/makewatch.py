"""Make rwatch.cpp by adding optional residue recording to unmodified rsolve."""
from pathlib import Path
root=Path(__file__).resolve().parent
s=(root/'rsolve.cpp').read_text(encoding='utf-8-sig')
s=s[:s.index('int main(int argc')]
s=s.replace('Row repair_factor(', '#include "watch.hpp"\nRow repair_factor(')
s=s.replace('Mat corrected(14);','watch.finish(tail,factors);\n Mat corrected(14);')
s=s.replace('progress(k,t0,0);','if(k<=last)watch.record(ring[k%(d+1)]);\n  progress(k,t0,0);')
s=s.replace('const string&output=""','const string&output=""')
s=s.replace('if(repair){assert(limit==0','watch.init(n,last,budget,modulus_name,residue_name);\n if(repair){assert(limit==0')
s=s.replace('void verify(Engine&','string modulus_name,residue_name;\nvoid verify(Engine&')
s+="""
int main(int argc,char**argv){
 startup();
 if(argc!=9||string(argv[1])!="repair"){
  fprintf(stderr,"repair META BIN COEFF OUTPUT BUDGET MODULUS RESIDUE\\n");return 1;
 }
 modulus_name=argv[7];residue_name=argv[8];
 Engine e(argv[2],argv[3],false);
 verify(e,argv[4],-1,0,stoi(argv[6]),argv[5]);
 return 0;
}
"""
for q in ('watch.init(','watch.record(','watch.finish('):assert s.count(q)==1
(root/'rwatch.cpp').write_text(s,encoding='utf-8')

