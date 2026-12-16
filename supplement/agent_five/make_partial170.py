"""Export lower-weight rows after the d=38 shift. This producer never claims a contradiction."""
from pathlib import Path
base=Path(__file__).resolve().parent
s=(base.parent/'border_rank.cpp').read_text(encoding='utf8')
def change(fr,to):
 global s
 assert s.count(fr)==1
 s=s.replace(fr,to)

change("    if(!unitFound)lower(d,L,elim);",'''    if(!unitFound)lower(d,L,elim);
    if(d==38 && !unitFound){
        assert(nv==7 && prime==13 && maxInputWeight<=26);
        int rank=0;
        for(auto &r:elim) if(!r.empty())++rank;
        cout<<"partial "<<d<<" columns "<<n<<" rank "<<rank<<" primitive "<<nlower<<" first "<<resumeWeight<<endl;
        ofstream dest("agent_five/lower170.txt");
        int nOut=0;
        for(int w=1;w<d;++w)nOut+=given[w].size();
        dest<<prime<<" "<<nOut<<"\\n";
        for(int w=1;w<d;++w)for(auto &f:given[w]){
            dest<<w<<" "<<f.size()<<"\\n";
            string raw;raw.reserve(24*f.size());
            for(auto [m,c]:f){
                int tot=0;
                for(int j=0;j<nv;j++){
                    int e=(m/unit[j])&127;
                    tot+=W[j]*e;
                    if(j){if(e>=10)raw.push_back('0'+e/10);raw.push_back('0'+e%10);raw.push_back(' ');}
                }
                assert(tot==w);
                assert(0<c && c<13);
                if(c>=10)raw.push_back('1');raw.push_back('0'+c%10);raw.push_back('\\n');
            }
            dest<<raw;
        }
        dest.close();
        assert(dest);
        cout<<"exported "<<nOut<<" rows; no contradiction claimed"<<endl;
        std::exit(0);
    }''')
(base/'partial170.cpp').write_text(s,encoding='utf8')

