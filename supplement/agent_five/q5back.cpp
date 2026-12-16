#define GLOBAL176_NO_MAIN
#define SHIFT176 47
#include "q5edge.cpp"
// Recover a polynomial combination without relying on stabilization of ranks.
using Source=pair<int,Key>;
struct Record {
    int n=0;
    vector<vector<U8>>hist;
    vector<pair<Key,int>>src;
    void read(const Step&L){
        n=L.n;hist=L.hist;src=L.src;
        for(int j=0;j<n;++j)if(!hist[j].empty())assert(unpack(hist[j],j));
    }
};
int main(int argc,char**argv){
    assert(argc==5);int D=stoi(argv[1]),K=stoi(argv[2]),power=stoi(argv[3]);
    ofstream out(argv[4]);assert(out);
    auto start=Clock::now();
    System S;assert(D<=S.top&&K>=0&&K<S.K);
    vector<Record> saved(D+1);
    vector<int>rhs(S.loc.size());
    assert(S.w[K]+5*power<=D);
    assert(!K && !power);for(auto q:S.goal.f)rhs[S.loc.at(q.first)]=q.second;
    // Dense indexing for scalar modular convolution in the raw source basis.
    auto index=[](Key key){
        unsigned a=key>>24,b=(key>>18)&63,d=(key>>12)&63,h=(key>>6)&63,k=key&63;
        assert(!h);return int(((a*46+b)*23+d)*9+k);
    };
    assert(S.top<=90);
    vector<int> lookup(91*46*23*9,-1);
    for(auto &x:S.loc){int j=index(x.first);assert(lookup.at(j)==-1);lookup[j]=x.second;}
    for(auto &e:S.eq)for(auto&t:e.f)t.first=index(t.first);
    for(int i=D;i>=0;--i){
        // Project the lower part of the current residual to weight i-1.
        vector<U8> cur;
        for(int l=0;l<i;++l){
            Step L;load(L,l);
            if(l>=46&&!saved[l].n)saved[l].read(L);
            cur=L.compress(rhs,cur);
        }
        Step L;load(L,i);if(!saved[i].n)saved[i].read(L);
        vector<int> alpha;
        auto rr=L.compress(rhs,cur,&alpha);
        for(auto v:rr)assert(!v);
        int nz=0;
        vector<vector<pair<Key,vector<int>>>> tasks(i+1);
        tasks[i].emplace_back(0U,move(alpha));
        for(int h=i;h>=0;--h)for(auto &task:tasks[h]){
            auto &R=saved[h];auto&y=task.second;
            assert(R.n==int(y.size()));
            vector<vector<int>> shift(5);
            for(int j=R.n-1;j>=0;--j)if(y[j]){
                auto&his=R.hist[j];assert(!his.empty());
                int c=y[j]*unpack(his,j)%13;assert(c>0);
                auto [q,idx]=R.src[j];
                if(idx<0){
                    int g=int(q);assert(g>0&&g<=4);
                    int t=h-S.cost(g);
                    assert(t>=46&&saved[t].n>0);
                    if(shift[g].empty())shift[g].assign(saved[t].n,0);
                    int &v=shift[g].at(-1-idx);v=(v+c)%13;
                }else{
                    Key r=task.first+q;
                    assert(wt(r)+S.eq[idx].w==i);
                    out<<K<<' '<<D<<' '<<idx<<' '<<(r>>24);
                    for(int k=3;k>=1;--k)out<<' '<<((r>>(6*k))&63);
                    out<<' '<<c<<'\n';nz++;
                    int b=index(r);
                    for(auto kv:S.eq[idx].f){
                        int jj=lookup[b+kv.first];assert(jj>=0);
                        rhs[jj]+=(13-c)*kv.second;
                    }
                }
                for(int k=0;k<j;++k)if(int a=unpack(his,k))y[k]=(y[k]+c*a)%13;
            }
            for(int g=1;g<=4;++g)if(!shift[g].empty()){
                int t=h-S.cost(g);
                tasks[t].emplace_back(task.first+(Key(1)<<(6*g)),move(shift[g]));
            }
        }
        for(auto&x:rhs)x%=13;
        for(int j=L.first;j<L.first+L.nadd;++j)assert(!rhs[j]);
        if(i<46)saved[i]=Record();
        out.flush();
        cout<<"weight "<<i<<" multipliers "<<nz<<" seconds "<<chrono::duration<double>(Clock::now()-start).count()<<endl;
    }
    for(auto x:rhs)assert(!x);
}

