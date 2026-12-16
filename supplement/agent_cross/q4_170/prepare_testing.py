"""Projected scalar dry-run at T=6. Does not generate a polynomial certificate."""
from pathlib import Path
b=Path(__file__).resolve().parent
s=(b/'present.cpp').read_text()
s=s.replace('for(int d=0;d<=top;++d)prepare(d);','''for(auto&e:eq){
            unordered_map<int,int> v;
            for(auto t:e.lo){
                for(int j=0;j<t.k;++j)t.a=t.a*6%13;
                v[t.m]+=t.a;
            }
            e.lo.clear();
            for(auto kv:v)if(kv.second%13)e.lo.push_back({kv.first,0,kv.second%13});
        }
        for(int d=0;d<=top;++d)prepare(d);''')
s=s.replace('size0[d]=width(d)+(d<2?0:size0[d-2]);','size0[d]=width(d);')
s=s.replace('for(int s=v.w,t=w-2*k;s>=0;s-=2,t-=2)','for(int s=v.w,t=w-2*k;s>=0;s=-1)')
s=s.replace('relations.bin','preview.bin')
t=(b/'trial.cpp').read_text().replace('#include "present.cpp"',s)
t=t.replace('relations.bin','preview.bin').replace('path_','preview_')
t=t.replace('size0[d]=width(d)+(d<2?0:size0[d-2]);','size0[d]=width(d);')
t=t.replace('c=c*q%13;s+=width(d);','break;')
t=t.replace('int main(int argc,char**argv){\n    assert(argc==4);','int main(int argc,char**argv){\n    assert(argc==4);\n    assert(present_entry(2,argv)==0);fill_n(dim,MAX,0);fill_n(size0,MAX,0);')
(b/'preview.cpp').write_text(t)

