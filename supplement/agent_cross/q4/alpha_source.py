from pathlib import Path
p=Path(__file__).resolve().parent
s=(p.parent/'layer176.cpp').read_text(encoding='utf-8-sig')
s=s.replace('#include "rank_kernel176.hpp"','#include "../rank_kernel176.hpp"')
s=s.replace('assert(argc==4||argc==5);','assert(argc==6);').replace('const int fix=argc==5?stoi(argv[4]):-1;', 'const int fix=stoi(argv[4]);int target=stoi(argv[5]);')
s=s.replace('top<64','top<100')
s=s.replace('#ifdef EDGEZERO\n    ifstream targets','#if 1\n    ifstream targets')
s=s.replace('int a,b,d,k,v;targets>>a>>b>>d>>k>>v;', 'int a,b,d,k,v,h;targets>>k>>a>>b>>d>>h>>v;')
s=s.replace('e.f.emplace_back(encode(a,b,d,0,k),v);','for(int l=0;l<a;l++)v=v*fix%13;e.f.emplace_back(encode(0,b,d,h,k),v);')
s=s.replace('#ifdef EDGEZERO\n        for(int k=0;k<int(goalset.size());k++){','#if 1\n        for(int k=0;k<int(goalset.size());k++){\n            if(target>=0&&k!=target)continue;')
s=s.replace('rhs[ix]=q.second;', 'rhs[ix]=(rhs[ix]+q.second)%13;')
s=s.replace('#ifdef EDGEZERO\n            cout','#if 1\n            cout').replace('sec()>65','sec()>110')
(p/'alpha.cpp').write_text(s,encoding='utf-8')
