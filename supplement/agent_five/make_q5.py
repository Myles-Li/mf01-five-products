"""Adapt the checked 9-vector search to D6=0, with a polynomial target."""
from pathlib import Path
here=Path(__file__).resolve().parent
s=(here/'global170.cpp').read_text()
s=s.replace('path="agent_five/"','path="agent_five/q5/"')
s=s.replace('path+"global170.txt"','path+"../Q5edge.txt"')
s=s.replace('System(){','''Equation goal;
    System(){
        ifstream t0(path+"../Q5targets.txt");
        int ng,m0; t0>>ng>>goal.w>>m0;assert(t0&&ng>0&&goal.w==6);
        for(int j=0;j<m0;j++){
            int a,b,d,k,v;t0>>a>>b>>d>>k>>v;assert(t0&&v>0&&v<13);
            goal.f.emplace_back(encode(a,b,d,0,k),v);
        }
''')
s=s.replace('for(Key t:mon(top-w[i],i))','for(Key t:mon(top-w[i],i)) if(!(t&(63u<<6)))')
s=s.replace('for(Key s:mon(top-eq[j].w,0))','for(Key s:mon(top-eq[j].w,0)) if(!(s&(63u<<6)))')
s=s.replace('Key t=encode(a,b,d,h,i);','assert(!h); Key t=encode(a,b,d,h,i);')
j=s.index('        if(!rep[loc.at(encode(0,0,0,d/5,0))]')
k=s.index('        return false;',j)
s=s[:j]+'''        if(d>=6){
            Acc out(f);
            for(auto q:goal.f)rep[loc.at(q.first)].add(out,q.second);
            if(all_of(out.begin(),out.end(),[](U16 x){return x%13==0;})){
                cout<<"target z^"<<d-6<<" g"<<endl;return true;
            }
        }
'''+s[k:]
(here/'q5').mkdir(exist_ok=True)
(here/'q5edge.cpp').write_text(s)
s=(here/'recover170.cpp').read_text().replace('#include "global170.cpp"','#include "q5edge.cpp"')
s=s.replace('rhs[S.loc.at(encode(0,0,0,power,K))]=1;','assert(!K && !power);for(auto q:S.goal.f)rhs[S.loc.at(q.first)]=q.second;')
s=s.replace('return int((((a*36+b)*18+d)*15+h)*9+k);','assert(!h);return int(((a*46+b)*23+d)*9+k);')
s=s.replace('assert(S.top<=70);','assert(S.top<=90);')
s=s.replace('lookup(71*36*18*15*9,-1)','lookup(91*46*23*9,-1)')
(here/'q5back.cpp').write_text(s)

