// Exact reachability rank over the same prime field.
// Relate multiplication by X, Y via reduction of [X | I].
#define main basic_rank_main
#include "border_rank.cpp"
#undef main
static void read_block(ifstream& f, int n, vector<Row>& a){
    for(auto& v:a){
        v.resize(n);
        f.read((char*)v.data(),n);
        assert(f && *max_element(v.begin(),v.end())<prime);
        while(!v.empty()&&!v.back())v.pop_back();
    }
}
static int getint(ifstream& f){
    int n;f.read((char*)&n,sizeof(n));assert(f);
    return n;
}
static int getc0(const Row& v,int i){return i<(int)v.size()?v[i]:0;}
static Row mix(const array<int,4>& c,const array<vector<Row>,4>& mats,int k,int n){
    Sum s(n);
    for(int j=0;j<4;j++)if(c[j])add(s,c[j],mats[j][k]);
    return pack(s);
}
static Row monic(const Sum& v,int n,int inv) {
    Row r(n);
    while(n && (v[n-1]%prime)==0)n--;
    r.resize(n);
    for(int j=0;j<n;j++)r[j]=uint8_t(v[j]*inv%prime);
    return r;
}
struct Inverse {
    int n,m;
    vector<Row> pivot;
    explicit Inverse(int cols,int len=0):n(cols),m(len?len:cols),pivot(m){}
    bool insert(const Row& v,int k){
        assert((int)v.size()<=m);
        Sum s(n+m);
        s[k]=1;
        for(int i=0;i<(int)v.size();i++)s[n+i]=v[i];
        s.allow(prime);
        for(int i=m-1;i>=0;i--){
            int c=s[n+i]%prime;
            if(!c)continue;
            if(pivot[i].empty()){
                pivot[i]=monic(s,n+i+1,invp[c]);
                assert(pivot[i][n+i]==1);
                return true;
            }
            add(s,prime-c,pivot[i]);
        }
        return false;
    }
    Row solve(const Row& v)const {
        assert((int)v.size()<=m);
        Sum s(n+m);
        // Begin with minus v so that the companion ends with +v X^{-1}.
        for(int i=0;i<(int)v.size();i++)s[n+i]=prime-v[i];
        s.allow(prime);
        for(int i=m-1;i>=0;i--){
            int c=s[n+i]%prime;
            if(c && pivot[i].empty())throw runtime_error("outside image");
            if(c)add(s,prime-c,pivot[i]);
            assert(s[n+i]%prime==0);
        }
        s.resize(n);return pack(s);
    }
};
struct Echelon {
    int n;
    vector<Row> basis;
    int rk=0;
    explicit Echelon(int n):n(n),basis(n){}
    int include(const Row& v) {
        Sum s(n);
        for(int i=0;i<(int)v.size();i++)s[i]=v[i];
        s.allow(prime);
        for(int i=int(v.size())-1;i>=0;i--){
            int c=s[i]%prime;if(!c)continue;
            if(basis[i].empty()){
                basis[i]=monic(s,i+1,invp[c]);
                assert(basis[i][i]==1);
                rk++;return i;
            }
            add(s,prime-c,basis[i]);
        }
        return -1;
    }
};
static Row times(const Row& v,const vector<Row>& M,int n){
    Sum s(n);
    for(int i=0;i<(int)v.size();i++)if(v[i])add(s,v[i],M[i]);
    return pack(s);
}
#ifndef RECT_CYCLE
int main(int argc,char**argv){
    // input, b1,b2,b3, then an arbitrary linear combination y0..y3, optional second action
    assert(argc>=9);
    ifstream f(argv[1],ios::binary);
    prime=getint(f);
    int n=getint(f),m=getint(f);
    assert(prime>=33 && prime<256 && n>=1 && n<=12000 && m>=1 && m<=256);
    for(int i=1;i<prime;i++){
        for(int j=1;j<prime;j++)if(i*j%prime==1)invp[i]=j;
        assert(invp[i]);
    }
    vector<Row> seeds(m);
    read_block(f,n,seeds);
    array<vector<Row>,4> mats;
    for(auto& M:mats){M.resize(n);read_block(f,n,M);}
    array<int,4> x={1,stoi(argv[2]),stoi(argv[3]),stoi(argv[4])};
    array<int,4> y={stoi(argv[5]),stoi(argv[6]),stoi(argv[7]),stoi(argv[8])};
    for(int c:x)assert(0<=c && c<prime);
    for(int c:y)assert(0<=c && c<prime);
    auto start=chrono::steady_clock::now();
    auto wall=[&](){return chrono::duration<double>(chrono::steady_clock::now()-start).count();};
    auto matrix=[&](array<int,4> c){
        vector<Row> M(n);
        for(int j=0;j<n;j++)M[j]=mix(c,mats,j,n);
        return M;
    };
    Inverse inv(n);
    auto X=matrix(x);
    for(int j=0;j<n;j++)if(!inv.insert(X[j],j)){
        cout<<"singular at "<<j<<endl;return 2;
    }
    cout<<"invertible "<<n<<" time "<<wall()<<endl;
    Echelon A(n);
    vector<int> pending;
    auto push=[&](const Row& v){
        int i=A.include(v);if(i>=0)pending.push_back(i);
    };
    for(auto& v:seeds)push(v);
    auto cycle=[&](const vector<Row>& Y,int first){
        for(int j=first;j<(int)pending.size();j++){
            const Row& v=A.basis[pending[j]];
            auto u=times(v,Y,n);
            auto w=inv.solve(u);
            if(j<5 || j%50==0){
                assert(times(w,X,n)==u);
                if(wall()>140)throw runtime_error("time limit");
            }
            push(w);
        }
    };
    auto Y=matrix(y);
    cycle(Y,0);
    cout<<"first rank "<<A.rk<<" left "<<n-A.rk<<" seconds "<<wall()<<endl;
    if(argc>=10){
        int i=stoi(argv[9]);assert(i>=0 && i<4);
        int last=A.rk;
        cycle(mats[i],0);
        cycle(Y,last);
        cout<<"second rank "<<A.rk<<" left "<<n-A.rk<<" seconds "<<wall()<<endl;
    }
    return 0;
}
#endif
