// Counterpart of q4/alpha.cpp for fixed T rather than fixed a/z.
// The output is an ordinary polynomial identity checked without this program.
#define KERNEL_ONLY
#include "agent_cross/q4/alpha.cpp"
static vector<Key> termsT(int bound,int i){
    vector<Key> a;
    for(int h=0;5*h<=bound;h++)for(int d=0;5*h+4*d<=bound;d++)
        for(int z=0;z+4*d+5*h<=bound;z++)a.push_back(encode(z,0,d,h,i));
    return a;
}
int main(int argc,char**argv){
    // PATH T cap target(0=g,5=g^2) zpower linear-root[-1=none] multiplicity out
    assert(argc==9);
    string base=argv[1];
    int T=stoi(argv[2]),top=stoi(argv[3]),target=stoi(argv[4]),u=stoi(argv[5]);
    int root=stoi(argv[6]),count=stoi(argv[7]);
    assert(T>=0&&T<13&&top>=45&&top<=95&&(target==0||target==5));
    assert(u>=0&&count>=0&&count<=32&&(count==0||(root>=0&&root<13)));
    ofstream out(argv[8]);assert(out);
    ifstream in(base+"/relative.txt");int K,N;in>>K>>N;assert(K==9&&N==36);
    vector<int>w(K);
    vector<vector<Key>> byCol(top+1);
    vector<vector<pair<Key,int>>> byRow(top+1);
    for(int i=0;i<K;++i){
        in>>w[i];
        for(Key t:termsT(top-w[i],i))byCol[wt(t)+w[i]].push_back(t);
    }
    auto read=[&](ifstream&f){
        Equation e;
        int n;f>>e.w>>n;assert(f&&n>0&&e.w<=top);
        unordered_map<Key,int> values;
        for(int j=0;j<n;++j){
            int i,z,d,h,v,a;f>>i>>z>>d>>h>>v>>a;
            assert(f&&0<=i&&i<K&&v>=0&&a>0&&a<13);
            Key k=encode(z,0,d,h,i);assert(wt(k)+w[i]+2*v<=e.w);
            for(int l=0;l<v;l++)a=a*T%13;
            values[k]+=a;
        }
        for(auto kv:values)if(kv.second%13)e.f.emplace_back(kv.first,kv.second%13);
        return e;
    };
    vector<Equation>eq;
    for(int j=0;j<N;++j){
        eq.push_back(read(in));
        for(Key s:termsT(top-eq[j].w,0))byRow[wt(s)+eq[j].w].emplace_back(s,j);
    }
    ifstream targets(base+"/six.txt");
    Equation e;
    for(int i=0;i<=target;++i)e=read(targets);
    assert(e.w==(target?12:6));
    vector<int>coeff(1,1);
    for(int j=0;j<count;++j){
        coeff.push_back(0);
        for(int i=j+1;i>=0;i--)coeff[i]=((i?coeff[i-1]:0)+(13-root)*coeff[i])%13;
    }
    Equation goalT;goalT.w=e.w+u+count;
    for(auto kv:e.f)for(int j=0;j<=count;j++)if(coeff[j])
        goalT.f.emplace_back(kv.first+encode(u+j,0,0,0,0),kv.second*coeff[j]%13);
    vector<Equation> goalset={goalT};
    int fix=0;
    target=0;
    unordered_map<Key,int> loc;
    vector<Step> levels(top+1);
    vector<Coord> rep;
    int f=0;
    auto start=chrono::steady_clock::now();
    auto sec=[&](){return chrono::duration<double>(chrono::steady_clock::now()-start).count();};

    for(int d=0;d<=top;++d){
        auto&L=levels[d];auto&rows=byRow[d];auto&cols=byCol[d];
        int first=int(rep.size()),m=int(cols.size()),n=m+f;
        if(n>6800||sec()>155){cout<<"limit"<<endl;return 3;}
        L.init(first,m,f);
        sort(cols.begin(),cols.end());
        for(auto t:cols)assert(loc.emplace(t,int(loc.size())).second);
        sort(rows.rbegin(),rows.rend());
        vector<U8> used(n);
        for(auto s:rows){
            fill(used.begin(),used.end(),0);Acc y(n);
            for(auto kv:eq[s.second].f){
                int k=loc.at(kv.first+s.first);
                if(k>=first)y[k-first]=U16(kv.second);
                else rep[k].add(y,m,kv.second);
            }
            for(int i=0;i<n;++i)if(int a=y[i]%13){
                auto&p=L.piv[i];
                if(!p.empty()){
                    used[i]=U8(13-a);
                    y.add(i,p,13-a);
                }else{
                    used[i]=U8(inverses[a]);p.resize(n-i);
                    for(int j=i;j<n;++j)p[j-i]=U8(y[j]%13*inverses[a]%13);
                    assert(p[0]==1);L.rk++;
                    L.hist[i].assign(used.begin(),used.begin()+i+1);
                    L.src[i]=s;break;
                }
            }
        }
        // Express all old and new monomials in the current free columns.
        int nn=n-L.rk,ct=0;
        for(int j=m;j<n;++j)if(L.piv[j].empty())L.freepos[j]=ct++;
        bool change=ct!=f;
        for(int j=0;j<m;++j)if(L.piv[j].empty())L.freepos[j]=ct++;
        assert(ct==nn);
        vector<Coord> state(n);
        for(int j=n-1;j>=0;--j){
            auto&p=L.piv[j];
            if(p.empty()){state[j].unit=L.freepos[j];continue;}
            Acc y(nn);
            for(int k=j+1;k<n;k++)if(p[k-j])state[k].add(y,0,13-p[k-j]);
            state[j].set(y);
        }
        if(change)for(Coord &v:rep){
            if(v.unit>=0){v=state[m+v.unit];continue;}
            Acc y(nn);
            for(int j=0;j<int(v.r.size());++j)if(v.r[j])state[m+j].add(y,0,v.r[j]);
            v.set(y);
        }
        for(int k=0;k<m;++k)rep.push_back(move(state[k]));
        for(auto&r:L.piv)pack(r);
        for(auto&r:L.hist)pack(r);
        f=nn;
        cout<<d<<" n "<<n<<" added "<<m<<" rows "<<rows.size()<<" residual "<<f<<" sec "<<sec()<<endl;
        // Recover polynomial linear combinations, then verify them independently in Python.
        for(int k=0;k<int(goalset.size());k++){
            if(target>=0&&k!=target)continue;
            auto &goal=goalset[k];if(goal.w>d)continue;
            Acc rvec(f);vector<int>rhs(rep.size());
            for(auto q:goal.f){
                int ix=loc.at(q.first);rhs[ix]=(rhs[ix]+q.second)%13;
                rep[ix].add(rvec,0,q.second);
            }
            if(any_of(rvec.begin(),rvec.end(),[](U16 t){return t%13!=0;}))continue;
            for(int i=d;i>=0;--i){
                if(levels[i].n==0)continue;
                vector<U8> cur;
                for(int l=0;l<i;++l)cur=levels[l].compress(rhs,cur);
                vector<int> alpha;
                auto &J=levels[i];
                auto rr=J.compress(rhs,cur,&alpha);
                for(auto q:rr)assert(!q);
                for(int j=J.n-1;j>=0;--j)if(alpha[j]){
                    auto &h=J.hist[j];assert(int(h.size())==(j+2)/2);
                    int y=alpha[j]*unpack(h,j)%13;
                    auto [r,ix]=J.src[j];
                    out<<k<<" "<<d<<" "<<ix;
                    for(int t=4;t>=1;--t)out<<" "<<((r>>(6*t))&(t==4?127:63));
                    out<<" "<<y<<"\n";
                    for(auto p:eq[ix].f){
                        int&x=rhs.at(loc.at(p.first+r));
                        x=(x+169-y*p.second)%13;
                    }
                    for(int l=0;l<j;++l)alpha[l]=(alpha[l]+y*unpack(h,l))%13;
                }
                for(int j=J.first;j<J.first+J.nadd;++j)assert(rhs[j]==0);
            }
            for(auto r:rhs)assert(!r);
            cout<<"  solved target "<<k<<" at "<<d<<endl;return 0;
        }
    }
    return 4;
}

