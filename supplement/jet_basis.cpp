// Pilot for filtered standard bases. Only used for finding a cutoff.
// Layers in increasing weight. Later labels first within each reduction.
#define main base_main
#include "border_rank.cpp"
#undef main
const int L=60;
vector<Key> mons;
unordered_map<Key,int> loc;
int deg(Key m){int d=0;for(int i=0;i<nv;i++)d+=W[i]*((m/unit[i])&127);return d;}
Key join(Key a,Key b){
    Key m=0;
    for(int i=0;i<nv;i++)m+=max((a/unit[i])&127,(b/unit[i])&127)*unit[i];
    return m;
}
bool divides(Key a,Key b){
    for(int i=0;i<nv;i++)if(((a/unit[i])&127)>((b/unit[i])&127))return false;
    return true;
}
int main(int argc,char**argv){
    assert(argc==3);
    int D=stoi(argv[2]);assert(D<L);
    ifstream f(argv[1]);int cnt=0;
    f>>prime>>nv>>cnt;
    assert(prime>32 && prime<256 && nv>0 && nv<=MAX);
    for(int i=0;i<nv;i++){f>>W[i];unit[i]=Key(1)<<((nv-i-1)*7);}
    for(int i=1;i<prime;i++){
        for(int j=1;j<prime;j++)if(i*j%prime==1)invp[i]=j;
        assert(invp[i]);
    }
    int end[L],begin[L];vector<int> weights;
    for(int d=D;d>=0;d--){
        begin[d]=(int)mons.size();
        enumerate(0,d,0,mons);
        end[d]=(int)mons.size();
        for(int i=begin[d];i<end[d];i++){
            loc.emplace(mons[i],i);
            weights.push_back(d);
        }
    }
    const int N=(int)mons.size();
    vector<vector<Row>> carry(D+1);
    vector<vector<pair<int,int>>> pairs(D+1);
    vector<Key> M;
    vector<int> pivot(N,-1);
    vector<vector<pair<Key,int>>> rules;
    for(int i=0;i<cnt;i++){
        Row v(N);int n;f>>n;
        for(int j=0;j<n;j++){
            Key key=0;int t;
            for(int r=0;r<nv;r++){f>>t;assert(t>=0 && t<=60);key+=t*unit[r];}
            f>>t;assert(f && 0<=t && t<prime);
            if(deg(key)<=D)v[loc.at(key)]=t;
        }
        while(!v.empty()&&!v.back())v.pop_back();
        if(v.size())carry[weights[v.size()-1]].push_back(move(v));
    }
    auto start=chrono::steady_clock::now();
    int total=0,steps=0;
    for(int d=0;d<=D;d++){
        vector<Row> cache(end[d]-begin[d]);
        auto multiple=[&](int k,Key shift,int n){
            Row t(n);
            for(auto [m,c]:rules[k]){
                auto a=loc.find(m+shift);
                if(a!=loc.end()){assert(a->second<n);t[a->second]=c;}
            }
            return t;
        };
        auto process=[&](Sum s){
            for(int i=(int)s.size()-1;i>=begin[d];i--){
                int c=s[i]%prime;
                if(!c)continue;
                if(pivot[i]<0){
                    int k=(int)M.size();
                    M.push_back(mons[i]);
                    rules.emplace_back();
                    for(int j=0;j<=i;j++)if(s[j]%prime)
                        rules.back().emplace_back(mons[j],(s[j]%prime)*invp[c]%prime);
                    for(int h=0;h<k;h++){
                        Key m=join(M[k],M[h]);int e=deg(m);
                        if(e<=D && m!=M[k]+M[h]){
                            assert(e>d);pairs[e].emplace_back(k,h);
                        }
                    }
                    for(int j=begin[D-d];j<N;j++){
                        int a=loc.at(mons[j]+M[k]);
                        if(pivot[a]<0)pivot[a]=k;
                    }
                    return;
                }
                int k=pivot[i];
                Row& g=cache[i-begin[d]];
                if(g.empty())g=multiple(k,mons[i]-M[k],i+1);
                assert(g.back()==1);
                add(s,prime-c,g);steps++;
            }
            s.resize(begin[d]);
            Row v=pack(s);
            if(!v.empty())carry[weights[v.size()-1]].push_back(move(v));
        };
        for(Row& v:carry[d]){
            Sum s(v.size());
            add(s,1,v);
            process(move(s));
        }
        vector<Row>().swap(carry[d]);
        unordered_map<Key,int> seen;
        for(auto [k,h]:pairs[d]){
            Key m=join(M[k],M[h]);
            if(!seen.emplace(m,1).second)continue;
            vector<int> U,A;
            for(int i=0;i<(int)M.size();i++)if(divides(M[i],m)){
                U.push_back(i);A.push_back(i);
            }
            for(int i=0;i<(int)U.size();i++)for(int j=0;j<i;j++){
                Key a=M[U[i]],b=M[U[j]];
                if(A[i]!=A[j] && (join(a,b)!=m || a+b==m)){
                    int old=A[i],target=A[j];
                    for(int& y:A)if(y==old)y=target;
                }
            }
            sort(A.begin(),A.end());A.erase(unique(A.begin(),A.end()),A.end());
            int n=loc.at(m)+1;
            for(int i=1;i<(int)A.size();i++){
                Sum s(n);
                add(s,1,multiple(A[0],m-M[A[0]],n));
                add(s,prime-1,multiple(A[i],m-M[A[i]],n));
                process(move(s));
            }
        }
        int dim=count(pivot.begin()+begin[d],pivot.begin()+end[d],-1);
        total+=dim;
        double sec=chrono::duration<double>(chrono::steady_clock::now()-start).count();
        if(d>=18)cout<<d<<" "<<dim<<" sum "<<total<<" active "<<M.size()<<" steps "<<steps<<" s "<<sec<<endl;
        if(sec>90)return 3;
    }
    return 0;
}
