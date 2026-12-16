#define KERNEL_ONLY
#include "layer170.cpp"
#include <cstdio>
using Clock=chrono::steady_clock;
const string path="agent_five/b5/";
struct Dense {
    int len=0; // nonnegative trailing length, or -(unit position from right)-1
    vector<U8> v;
    int reach()const{return len<0?-len:len;}
    void unit(int k){len=-k-1;vector<U8>().swap(v);}
    void extract(const Acc& y){
        int i=0,n=int(y.size());while(i<n&&y[i]%13==0)i++;
        len=n-i;
        vector<U8> s((len+1)/2);
        for(int j=0;j<len;j++)s[j/2]|=U8((y[i+j]%13)<<(4*(j%2)));
        v.swap(s);
    }
    void add(Acc&y,int a)const{
        assert(reach()<=int(y.size()));
        if(len<0)y.add(int(y.size())+len,a);
        else if(len)y.addPacked(int(y.size())-len,v,a);
    }
};
#ifdef FAST176
#include "fast170.hpp"
#endif
template<class T> void put(FILE*f,const T&v){assert(fwrite(&v,sizeof(T),1,f)==1);}
template<class T> void take(FILE*f,T&v){assert(fread(&v,sizeof(T),1,f)==1);}
void putvec(FILE*f,const vector<U8>&v){
    put(f,int(v.size()));if(!v.empty())assert(fwrite(v.data(),1,v.size(),f)==v.size());
}
void takevec(FILE*f,vector<U8>&v){
    int n;take(f,n);assert(n>=0&&n<1000000);v.resize(n);if(n)assert(fread(v.data(),1,n,f)==n);
}
#ifdef TRIAL176
string tape(int d){return path+string(d<=38?"glvl":"tlvl")+to_string(d)+".bin";}
#else
string tape(int d){return path+"glvl"+to_string(d)+".bin";}
#endif
void dump(const Step&L,int d){
    auto f=fopen(tape(d).c_str(),"wb");assert(f);
    put(f,L.first);put(f,L.nadd);put(f,L.old);put(f,L.rk);
    for(int j=0;j<L.n;++j){
        put(f,L.freepos[j]);put(f,L.src[j].first);put(f,L.src[j].second);
        putvec(f,L.piv[j]);putvec(f,L.hist[j]);
    }
    assert(fclose(f)==0);
}
void load(Step&L,int d){
    auto f=fopen(tape(d).c_str(),"rb");assert(f);
    int first,m,k;take(f,first);take(f,m);take(f,k);L.init(first,m,k);take(f,L.rk);
    for(int j=0;j<L.n;++j){
        take(f,L.freepos[j]);take(f,L.src[j].first);take(f,L.src[j].second);
        takevec(f,L.piv[j]);takevec(f,L.hist[j]);
    }
    assert(fclose(f)==0);
}
#ifdef TRIAL176
string snap(int d){return path+string(d<=38?"state":"tstate")+to_string(d)+".bin";}
#else
string snap(int d){return path+"state"+to_string(d)+".bin";}
#endif
void checkpoint(const vector<Dense>&rep,int f,int d){
    auto file=fopen(snap(d).c_str(),"wb");assert(file);
    put(file,f);put(file,int(rep.size()));
    for(auto&r:rep){put(file,r.len);putvec(file,r.v);}
    assert(fclose(file)==0);
}
void restore(vector<Dense>&rep,int&f,int d){
    auto file=fopen(snap(d).c_str(),"rb");assert(file);
    int n;take(file,f);take(file,n);assert(n>0&&n<400000);
    rep.resize(n);
    for(auto&r:rep){take(file,r.len);takevec(file,r.v);}
    assert(fclose(file)==0);
}
struct System {
    int top,K,N;
    vector<int>w;
    vector<vector<Key>>byCol;
    vector<vector<pair<Key,int>>>byRow;
    vector<Equation>eq;
    unordered_map<Key,int>loc;
    vector<vector<Key>>active;
    Equation goal;
    System(){
        ifstream t0(path+"../B5targets.txt");
        int ng,m0; t0>>ng>>goal.w>>m0;assert(t0&&ng>0&&goal.w==6);
        for(int j=0;j<m0;j++){
            int a,b,d,k,v;t0>>a>>b>>d>>k>>v;assert(t0&&v>0&&v<13);
            goal.f.emplace_back(encode(a,b,d,0,k),v);
        }

        ifstream in(path+"../B5edge.txt");in>>top>>K>>N;assert(in&&K==9&&top<=90);
        w.resize(K);byCol.resize(top+1);byRow.resize(top+1);eq.resize(N);active.resize(top+1);
        for(int i=0;i<K;++i){
            in>>w[i];for(Key t:mon(top-w[i],i)) if(!(t&(63u<<6)))byCol[wt(t)+w[i]].push_back(t);
        }
        for(int j=0;j<N;++j){
            int n;in>>eq[j].w>>n;assert(in&&n>=0);
            eq[j].f.reserve(n);
            for(int l=0;l<n;++l){
                int i,a,b,d,h,c;in>>i>>a>>b>>d>>h>>c;
                assert(!h); Key t=encode(a,b,d,h,i);
                assert(in&&i>=0&&i<K&&wt(t)+w[i]<=eq[j].w&&c>0&&c<13);
                eq[j].f.emplace_back(t,c);
            }
            for(Key s:mon(top-eq[j].w,0)) if(!(s&(63u<<6)))byRow[wt(s)+eq[j].w].emplace_back(s,j);
        }
        for(int d=0;d<=top;++d){
            auto&cols=byCol[d];sort(cols.begin(),cols.end());
            for(auto t:cols)assert(loc.emplace(t,int(loc.size())).second);
            auto&rows=byRow[d];sort(rows.rbegin(),rows.rend());
        }
    }
    static int group(pair<Key,int>s){
        if(s.second<0)return int(s.first);
        for(int i=4;i>=1;i--)if(s.first>>(6*i))return i;
        return 0;
    }
    static int cost(int g){return g==1?5:g==2?4:g==3?2:1;}
    void prepareActive(int d,const Step&L){
        active[d+1]=byCol[d+1];
        assert(L.n==int(active[d].size()));
        for(int j=0;j<L.n;++j)if(L.freepos[j]>=0){
            assert(int(active[d+1].size())==int(byCol[d+1].size())+L.freepos[j]);
            active[d+1].push_back(active[d][j]);
        }
    }
    void initialize(int from){
        active[0]=byCol[0];
        for(int d=0;d<=from;d++){
            Step L;load(L,d);prepareActive(d,L);
        }
    }
    bool step(int d,vector<Dense>&rep,int&f){
        auto start=Clock::now();auto dt=[&](){return chrono::duration<double>(Clock::now()-start).count();};
        auto&rows=byRow[d];auto&cols=byCol[d];Step L;
        int first=int(rep.size()),m=int(cols.size()),n=m+f;
        L.init(first,m,f);
#ifdef FAST176
        double gen=0;
        auto rawrows=[&](const vector<pair<Key,int>>&rows){
        for(int t=0;t<int(rows.size());t+=fast::BS){
            double cp=dt();
            int r=min(fast::BS,int(rows.size())-t);
            vector<Acc>y(r,Acc(n));
            for(int i=0;i<r;++i){
                auto s=rows[t+i];
                for(auto kv:eq[s.second].f){
                    int k=loc.at(kv.first+s.first);
                    if(k>=first){assert(k<first+m);y[i][k-first]=U16(kv.second);}
                    else rep[k].add(y[i],kv.second);
                }
            }
            gen+=dt()-cp;
            fast::gauss(L,rows,t,y);
        }
        };
#ifdef SHIFT176
        assert(int(active[d].size())==n);
        for(int g=0;g<=4;g++){
            if(g==1)continue; int b=d-cost(g);
            if(g==0||d<SHIFT176||b<0||(b<SHIFT176&&g!=4)){
                vector<pair<Key,int>>v;
                for(auto x:rows)if(group(x)==g)v.push_back(x);
                rawrows(v);
                continue;
            }
            Step prev;load(prev,b);
            vector<vector<U8>>().swap(prev.hist);
            auto&basis=active[b];assert(prev.n==int(basis.size()));
            vector<pair<Key,int>>v;
            for(int j=0;j<prev.n;j++)if(!prev.piv[j].empty()&&group(prev.src[j])<=g)v.emplace_back(g,-1-j);
            if(v.empty())continue;
            Key unit=Key(1)<<(6*g);
            vector<pair<int,int>>units;
            vector<int>piv;vector<fast::Part>src;
            for(int j=0;j<prev.n;j++){
                int k=loc.at(basis[j]+unit);
                if(k>=first){
                    assert(k<first+m);
                    units.emplace_back(j,k-first);
                }else if(rep[k].len<0)units.emplace_back(j,n+rep[k].len);
                else if(rep[k].len){piv.push_back(j);src.push_back({&rep[k].v,rep[k].len});}
            }
            for(int t=0;t<int(v.size());t+=fast::BS){
                double cp=dt();
                int r=min(fast::BS,int(v.size())-t);vector<Acc>y(r,Acc(n));
                vector<U16*>ptr;
                for(int i=0;i<r;++i){
                    int ii=-1-v[t+i].second;auto &p=prev.piv[ii];ptr.push_back(y[i].data());
                    for(auto [j,k]:units)if(j>=ii)y[i][k]=U16(unpack(p,j-ii));
                }
                fast::update(ptr,m,n,src,[&](int i,int j){
                    int ii=-1-v[t+i].second;
                    return piv[j]>=ii?unpack(prev.piv[ii],piv[j]-ii):0;
                });
                gen+=dt()-cp;
                fast::gauss(L,v,t,y);
            }
            cout<<"g"<<g<<"x"<<v.size()<<"*"<<piv.size()<<' ';
        }
#else
        rawrows(rows);
#endif
        cout<<"source "<<gen<<" ";
#else
        vector<U8> used(n);
        for(auto s:rows){
            fill(used.begin(),used.end(),0);Acc y(n);
            for(auto kv:eq[s.second].f){
                int k=loc.at(kv.first+s.first);
                if(k>=first){assert(k<first+m);y[k-first]=U16(kv.second);}
                else rep[k].add(y,kv.second);
            }
            for(int i=0;i<n;++i)if(int a=y[i]%13){
                auto&p=L.piv[i];
                if(!p.empty()){
                    used[i]=U8(13-a);y.addPacked(i,p,13-a);
                }else{
                    used[i]=U8(inverses[a]);p.resize(n-i);
                    for(int j=i;j<n;++j)p[j-i]=U8(y[j]%13*inverses[a]%13);
                    assert(p[0]==1);L.rk++;pack(p);
                    L.hist[i].assign(used.begin(),used.begin()+i+1);pack(L.hist[i]);
                    L.src[i]=s;break;
                }
            }
        }
#endif
        double t0=dt();
        int nn=n-L.rk,ct=0,safe=f;
        for(int j=0;j<n;++j)if(L.piv[j].empty())L.freepos[j]=ct++;else safe=min(safe,n-j-1);
        assert(ct==nn);
#ifdef SHIFT176
        if(d<top)prepareActive(d,L);
#endif
        vector<Dense> state(n);
#ifdef FAST176
        fast::solve(L,state);
#else
        int tail=0;
        for(int j=n-1;j>=0;--j){
            auto&p=L.piv[j];
            if(p.empty()){state[j].unit(tail++);continue;}
            Acc y(tail);
            for(int k=j+1;k<n;k++)if(int v=unpack(p,k-j))state[k].add(y,13-v);
            state[j].extract(y);
        }
        assert(tail==nn);
#endif
        dump(L,d);
        auto oldrank=L.rk;
        vector<vector<U8>>().swap(L.piv);vector<vector<U8>>().swap(L.hist);
        double t1=dt();
        size_t changed=0;
#ifdef FAST176
        if(safe<f)changed=fast::convert(rep,state,safe,f,n);
#else
        if(safe<f)for(Dense &v:rep){
            if(v.reach()<=safe)continue;
            if(v.len<0){v=state[n+v.len];continue;}
            changed++;
            int pos=n-v.len;
            int width=L.freepos[pos]>=0?nn-L.freepos[pos]:nn;
            Acc y(width);
            for(int j=0;j<v.len;++j)if(int a=unpack(v.v,j))state[pos+j].add(y,a);
            v.extract(y);
        }
#endif
        for(int k=0;k<m;++k)rep.push_back(move(state[k]));
        f=nn;
        size_t sz=0;for(auto&r:rep)sz+=r.v.size();
        cout<<d<<" dim "<<f<<" new "<<m<<" rows "<<rows.size()<<" piv "<<oldrank
            <<" old "<<n-m-safe<<" changed "<<changed<<" MiB "<<(sz>>20)
            <<" phases "<<t0<<' '<<t1-t0<<' '<<dt()-t1<<endl;
        if(d>=6){
            Acc out(f);
            for(auto q:goal.f)rep[loc.at(q.first)].add(out,q.second);
            if(all_of(out.begin(),out.end(),[](U16 x){return x%13==0;})){
                cout<<"target z^"<<d-6<<" g"<<endl;return true;
            }
        }
        return false;
    }
};
#ifndef GLOBAL176_NO_MAIN
int main(int argc,char**argv){
    assert(argc==3);System S;
    int from=stoi(argv[1]),end=stoi(argv[2]);
    assert(end<=S.top);
    vector<Dense>rep;int f=0;
    if(from>=0)restore(rep,f,from);
#ifdef SHIFT176
    S.initialize(from);
#endif
    for(int d=from+1;d<=end;++d){
        bool ok=S.step(d,rep,f);
        if(ok){cout<<"certificate at "<<d<<endl;return 0;}
    }
    checkpoint(rep,f,end);
}
#endif

