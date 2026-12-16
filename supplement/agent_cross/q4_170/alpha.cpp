#include "../rank_kernel176.hpp"
// Built independently of the checker. Input a weighted module matrix over
// F13[z,a,b,d,H]; D-W gives the missing exponent of z.
const int inverses[13]={0,1,7,9,10,8,11,2,5,3,4,6,12};
int wt(Key t){return (t>>24)+2*((t>>18)&63)+4*((t>>12)&63)+5*((t>>6)&63);}
struct Acc:vector<U16>{
    int steps=0;
    Acc(int n):vector<U16>(n){}
    void safe(){if(steps++>=450){for(auto&v:*this)v%=13;steps=1;}}
    void add(int pos,int a){safe();at(pos)+=a;}
    void add(int pos,const vector<U8>&r,int a){
        assert(pos>=0&&size_t(pos)+r.size()<=size()&&a>=0&&a<13);
        if(!a||r.empty())return;
        safe();axpy(data()+pos,r.data(),int(r.size()),a);
    }
    void addPacked(int pos,const vector<U8>&r,int a){
        assert(r.size()==(size()-pos+1)/2);
        safe();
        int j=0,n=int(size())-pos;
#ifndef PLAIN
        auto s=_mm256_set1_epi16(short(a));
        auto mask=_mm_set1_epi8(15);
        for(;j+16<=n;j+=16) {
            auto u=_mm_loadl_epi64((__m128i const*)(r.data()+j/2));
            auto x=_mm_and_si128(mask,_mm_unpacklo_epi8(u,_mm_srli_epi16(u,4)));
            auto y=_mm256_mullo_epi16(s,_mm256_cvtepu8_epi16(x));
            auto h=_mm256_loadu_si256((__m256i const*)(data()+pos+j));
            _mm256_storeu_si256((__m256i*)(data()+pos+j),_mm256_add_epi16(h,y));
        }
#endif
        for(;j<n;++j)at(pos+j)+=a*((r[j/2]>>(4*(j%2)))&15);
    }
};
void pack(vector<U8>&v){
    if(v.empty())return;
    vector<U8> r((v.size()+1)/2);
    for(size_t j=0;j<v.size();j++)r[j/2]|=v[j]<<(4*(j%2));
    v.swap(r);
}
int unpack(const vector<U8>&v,int j){return (v.at(j/2)>>(4*(j%2)))&15;}
struct Step{
    int first,nadd,old,n,rk;
    vector<vector<U8>> piv,hist;
    vector<pair<Key,int>> src;
    vector<int> freepos;
    void init(int first0,int m,int f){
        first=first0;nadd=m;old=f;n=m+f;rk=0;
        piv.resize(n);hist.resize(n);src.resize(n);freepos.assign(n,-1);
    }
    // Reduce in previous layers for certificate extraction only.
    vector<U8> compress(const vector<int>&base,const vector<U8>&prev,vector<int>*u=nullptr)const{
        assert(int(prev.size())==old);
        Acc y(n);vector<U8> z(n-rk);
        for(int j=0;j<nadd;++j)y[j]=U16(base[first+j]%13);
        for(int j=0;j<old;++j)y[nadd+j]=prev[j];
        if(u)u->assign(n,0);
        for(int i=0;i<n;++i)if(int a=y[i]%13){
            if(!piv[i].empty()){
                if(u)(*u)[i]=a;
                y.addPacked(i,piv[i],13-a);
            }else z.at(freepos[i])=U8(a);
        }
        return z;
    }
};
struct Coord{
    int unit=-1;
    vector<U8> r;
    void add(Acc&v,int start,int a)const{
        if(unit>=0)v.add(start+unit,a);
        else v.add(start,r,a);
    }
    void set(Acc&v){
        if(r.capacity()>v.size()+v.size()/10)vector<U8>().swap(r);
        r.resize(v.size());
        for(int i=0;i<int(v.size());++i)r[i]=U8(v[i]%13);
    }
};
#ifndef KERNEL_ONLY
int main(int argc,char**argv){
    assert(argc==6);
    const int fix=stoi(argv[4]);int target=stoi(argv[5]);
    assert(fix>=-1&&fix<13);
    ifstream in(argv[1]);ofstream out(argv[2]);bool byz=string(argv[3])=="z";
    int top,K,N;in>>top>>K>>N;
#ifdef EDGEZERO
    top=60;
    auto allowed=[](Key v){return ((v>>6)&63)==0;};
#else
    auto allowed=[&](Key v){return fix<0||!(v>>24);};
#endif
    assert(in&&top>0&&top<100&&K>0&&K<10&&N>0);
    vector<int>w(K);
    vector<vector<Key>> byCol(top+1);
    vector<vector<pair<Key,int>>> byRow(top+1);
    for(int i=0;i<K;++i){
        in>>w[i];
        for(Key t:mon(top-w[i],i))if(allowed(t))byCol[wt(t)+w[i]].push_back(t);
    }
    vector<Equation>eq(N);
    for(int j=0;j<N;++j){
        int n;in>>eq[j].w>>n;assert(in&&n>=0);
        unordered_map<Key,int> repl;
        for(int l=0;l<n;++l){
            int i,a,b,d,h,c;in>>i>>a>>b>>d>>h>>c;
            Key t=encode(a,b,d,h,i);
            assert(in&&i>=0&&i<K&&wt(t)+w[i]<=eq[j].w&&c>0&&c<13);
#ifdef EDGEZERO
            if(h)continue;
#endif
            if(fix<0)eq[j].f.emplace_back(t,c);
            else{
                for(int i=0;i<a;++i)c=c*fix%13;
                repl[t&0xffffff]+=c;
            }
        }
        for(auto kv:repl)if(kv.second%13)eq[j].f.emplace_back(kv.first,kv.second%13);
        for(Key s:mon(top-eq[j].w,0))if(allowed(s))byRow[wt(s)+eq[j].w].emplace_back(s,j);
    }
#if 1
    ifstream targets(argv[3]);vector<Equation>goalset;
    int ng;targets>>ng;assert(targets&&ng>0);
    for(int i=0;i<ng;++i){
        int w0,m;targets>>w0>>m;assert(targets&&m>0);
        Equation e;e.w=w0;
        for(int j=0;j<m;++j){
            int a,b,d,k,v,h;targets>>k>>a>>b>>d>>h>>v;
            assert(targets&&k>=0&&k<K&&v>0&&v<13&&a+2*b+4*d+w[k]<=w0);
            for(int l=0;l<a;l++)v=v*fix%13;e.f.emplace_back(encode(0,b,d,h,k),v);
        }
        goalset.push_back(move(e));
    }
#endif
    unordered_map<Key,int> loc;
    vector<Step> levels(top+1);
    vector<Coord> rep;
    int f=0;
    auto start=chrono::steady_clock::now();
    auto sec=[&](){return chrono::duration<double>(chrono::steady_clock::now()-start).count();};
    vector<int> done(K,-1);
    for(int d=0;d<=top;++d){
        auto&L=levels[d];auto&rows=byRow[d];auto&cols=byCol[d];
        int first=int(rep.size()),m=int(cols.size()),n=m+f;
        if(n>6800||sec()>110){cout<<"limit"<<endl;return 3;}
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
#if 1
        for(int k=0;k<int(goalset.size());k++){
            if(target>=0&&k!=target)continue;
            auto &goal=goalset[k];if(goal.w>d)continue;
            Acc rvec(f);vector<int>rhs(rep.size());
            for(auto q:goal.f){
                int ix=loc.at(q.first);rhs[ix]=(rhs[ix]+q.second)%13;
                rep[ix].add(rvec,0,q.second);
            }
            if(any_of(rvec.begin(),rvec.end(),[](U16 t){return t%13!=0;}))continue;
#else
        for(int k=0;k<K;++k){
            if(fix>=0&&k)continue;
            if(done[k]>=0||d<w[k]||(!byz&&(d-w[k])%5))continue;
            Key goal=encode(0,0,0,byz?0:(d-w[k])/5,k);
            auto &v=rep.at(loc.at(goal));
            if(v.unit>=0||any_of(v.r.begin(),v.r.end(),[](U8 t){return !!t;}))continue;
            vector<int> rhs(rep.size());rhs[loc.at(goal)]=1;
#endif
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
                    for(int t=4;t>=1;--t)out<<" "<<((r>>(6*t))&63);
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
#if 1
            cout<<"  solved target "<<k<<" at "<<d<<endl;return 0;
#else
            done[k]=d;cout<<"  solved "<<k<<" at "<<d<<endl;
#endif
        }
        if((fix>=0&&done[0]>=0)||find(done.begin(),done.end(),-1)==done.end())return 0;
    }
    return 4;
}
#endif
