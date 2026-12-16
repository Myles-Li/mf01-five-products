// Row reachability under X*w = Y*v for rectangular multiplication maps.
#define RECT_CYCLE
#include "cycle_rank.cpp"
int main(int argc,char**argv){
    assert(argc>=2);
    ifstream f(argv[1],ios::binary);
    prime=getint(f);
    int n=getint(f),k=getint(f);
    assert(prime>=33 && prime<256 && n>=1 && n<=9000 && k>=1 && k<=256);
    for(int i=1;i<prime;i++){
        for(int j=1;j<prime;j++)if(i*j%prime==1)invp[i]=j;
        assert(invp[i]);
    }
    vector<Row> seeds(k);
    read_block(f,n,seeds);
    int m=getint(f);
    assert(m>=n && m<=9000);
    vector<Row> X(n),Y(n);
    read_block(f,m,X);read_block(f,m,Y);
    assert(f.peek()==EOF);
    int a=argc>2?stoi(argv[2]):1;
    assert(a>0 && a<prime);
    auto start=chrono::steady_clock::now();
    auto wall=[&](){return chrono::duration<double>(chrono::steady_clock::now()-start).count();};
    Inverse inv(n,m);
    for(int j=0;j<n;j++){
        Sum s(m);
        add(s,1,X[j]);add(s,a,Y[j]);X[j]=pack(s);
        if(!inv.insert(X[j],j)){
            cout<<"singular at "<<j<<endl;return 2;
        }
    }
    cout<<"full rank "<<n<<" -> "<<m<<" time "<<wall()<<endl;
    Echelon A(n);
    vector<int> pending;
    auto push=[&](const Row& v){
        int i=A.include(v);if(i>=0)pending.push_back(i);
    };
    for(auto& v:seeds)push(v);
    for(int j=0;j<(int)pending.size();j++){
        const Row& v=A.basis[pending[j]];
        auto u=times(v,Y,m);
        Row w;
        try {w=inv.solve(u);}
        catch(const runtime_error&){
            cout<<"no lift at "<<j<<" rank "<<A.rk<<endl;return 4;
        }
        if(j<5 || j%100==0){
            assert(times(w,X,m)==u);
            if(wall()>180)throw runtime_error("time limit");
        }
        push(w);
    }
    cout<<"rank "<<A.rk<<" left "<<n-A.rk<<" seconds "<<wall()<<endl;
    return 0;
}
