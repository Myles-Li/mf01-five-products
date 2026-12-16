// Used only when compiled with TRANSFER. Work over F_p.
// Keep the rewriting rules for monomials that were initially free in a
// layer but pivoted after imposing the relations of that layer.
struct Rule {Key lead; int d; Row v;};
static vector<Rule> rules;
static vector<vector<Key>> standards;
static string termPath,resultPath;
static int origin;
static void transfer_init(const string& terms,const string& result,int d) {
    origin=d; termPath=terms;resultPath=result;
    standards.resize(d+1);
}
static void dump_code(int value,ofstream& out) {
    assert(value>=0);
    out.write((char*)&value,sizeof(value));
}
static void dump_row(const Row& v,int n,ofstream& out) {
    assert(v.size()<=n);
    out.write((const char*)v.data(),v.size());
    if(v.size()<n){
        Row pad(n-v.size());
        out.write((const char*)pad.data(),pad.size());
    }
}
static void seed_reduce(const vector<Key>& mons,const Layer& L,int n){
    // Every digit except the most significant one is <64. In the
    // lower digits, bit 6 marks borrow. Compare the full keys as well.
    Key mask=0;
    assert(origin/W[0]<128);
    for(int i=1;i<nv;i++){
        assert(origin/W[i]<64);
        mask|=unit[i]*64;
    }
    unordered_map<Key,int> index;
    index.reserve(mons.size());
    for(int i=0;i<(int)mons.size();i++)index.emplace(mons[i],i);
    ifstream data(termPath);
    ofstream out(resultPath,ios::binary);
    int p0=0,deg=0,num=0;
    data>>p0>>deg>>num;
    assert(data && out && p0==prime && deg==origin && num>=1);
    dump_code(prime,out);dump_code(n,out);dump_code(num,out);
    for(int h=0;h<num;h++){
        vector<uint64_t> buf(mons.size());
        int length=0;data>>length;
        assert(data && length>=0 && uint64_t(length+mons.size())*prime*prime<(1ULL<<62));
        for(int i=0;i<length;i++){
            Key key=0;
            int w=origin;
            for(int v=1;v<nv;v++){
                int e;data>>e;assert(data && e>=0 && e<64);
                key+=e*unit[v];w-=e*W[v];
            }
            assert(w>=0 && w%W[0]==0);
            key+=w/W[0]*unit[0];
            int a;data>>a;assert(a>=0 && a<prime && data);
            buf[index.at(key)]+=a;
        }
        Row seed(n);
        int active=0;
        for(int i=(int)mons.size()-1;i>=0;i--){
            int c=buf[i]%prime;
            if(!c)continue;
            Key m=mons[i];
            int id=L.get(m);
            if(id>=0){ seed[id]=uint8_t(c);continue; }
            ++active;
            const Rule* hit=nullptr;
            for(const Rule& r:rules)if(m>=r.lead && !((m-r.lead)&mask)){hit=&r;break;}
            assert(hit);
            Key offset=m-hit->lead;
            const auto& V=standards[hit->d];
            for(int j=0;j<(int)hit->v.size();j++)if(hit->v[j]){
                int k=index.at(V[j]+offset);
                assert(k<i);
                buf[k]+=c*hit->v[j];
            }
        }
        int nz=count_if(seed.begin(),seed.end(),[](auto x){return x!=0;});
        cout<<"seed "<<h<<" input "<<length<<" rewritten "<<active<<" output_nz "<<nz<<endl;
        dump_row(seed,n,out);
    }
    assert(out);
}
static void record_layer(int d,Layer& L,const Layer& final,const vector<int>& dst,const vector<Key>& mons) {
    if(d<=origin) {
        standards[d]=final.keep;
        for(int j=0;j<(int)dst.size();j++)if(dst[j]<0) {
            rules.push_back({L.keep[j],d,final.rep(dst[j])});
        }
        if(d==origin){
            size_t entries=0;
            for(auto& r:rules)entries+=r.v.size();
            cout<<"rules "<<rules.size()<<" bytes "<<entries<<endl;
            seed_reduce(mons,L,final.freeCount());
            rules.clear(); standards.clear();
        }
    }
    if(d==origin+4){
        // L.pos has the updated tags. Use final.keep and final.reps for their values.
        auto& A=all[origin];auto& B=all[origin+2];
        int n=A.freeCount();
#ifdef RECTANGLE
        assert(W[0]==1 && W[1]==2 && W[3]==4);
        int m=final.freeCount();
        ofstream out(resultPath,ios::binary|ios::app);
        assert(out);
        dump_code(m,out);
        for(int v:{3,0}){
            for(Key k:A.keep){
                Sum s(m);
                if(v==3){
                    int id=L.get(k+unit[3]);assert(id!=missing);
                    applyTerm(s,1,final,id);
                }else{
                    // Most shifts by Z stay standard. Fall back to a
                    // row product whenever a shift requires reduction.
                    int i=0;
                    while(i<3){
                        auto& L1=all[origin+i+1];
                        int id=L1.get(k+unit[0]);assert(id!=missing);
                        if(id<0)break;
                        k+=unit[0];i++;
                    }
                    if(i==3){
                        int id=L.get(k+unit[0]);assert(id!=missing);
                        applyTerm(s,1,final,id);
                    }else{
                        auto& L1=all[origin+i+1];
                        Row r=L1.rep(L1.get(k+unit[0]));
                        for(int j=i+2;j<=4;j++){
                            const Layer& previous=all[origin+j-1];
                            const Layer& tags=(j==4?L:all[origin+j]);
                            const Layer& target=(j==4?final:tags);
                            Sum u(target.freeCount());
                            for(int h=0;h<(int)r.size();h++)if(r[h]){
                                int id=tags.get(previous.keep[h]+unit[0]);
                                assert(id!=missing);
                                applyTerm(u,r[h],target,id);
                            }
                            r=pack(u);
                        }
                        dump_row(r,m,out);continue;
                    }
                }
                dump_row(pack(s),m,out);
            }
            cout<<"saved rectangular map "<<v<<" "<<n<<" -> "<<m<<endl;
        }
        assert(out);
#else
        assert(final.freeCount()==n && W[0]==2 && W[1]==2 && W[3]==4);
        ofstream out(resultPath,ios::binary|ios::app);
        assert(out);
        // Rows of multiplication by p4, Z^2, Z*p2, p2^2.
        auto add_mono=[&](Sum& s,int c,Key m){
            int id=L.get(m);assert(id!=missing);
            applyTerm(s,c,final,id);
        };
        for(auto [i,j]:vector<pair<int,int>>{{3,-1},{0,0},{0,1},{1,1}}){
            for(Key m:A.keep){
                Sum s(n);
                if(j<0)add_mono(s,1,m+unit[i]);
                else{
                    int id=B.get(m+unit[i]);assert(id!=missing);
                    if(id>=0)add_mono(s,1,B.keep[id]+unit[j]);
                    else{
                        auto& v=B.rep(id);
                        for(int k=0;k<(int)v.size();k++)if(v[k])add_mono(s,v[k],B.keep[k]+unit[j]);
                    }
                }
                dump_row(pack(s),n,out);
            }
            cout<<"saved map "<<i<<" "<<j<<endl;
        }
        assert(out);
#endif
    }
}
