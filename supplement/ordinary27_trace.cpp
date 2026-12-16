// A top coefficient functional for the five-row complete intersection.
// Uses only the existing homogeneous border elimination; replay checks in Python.
#define FROBENIUS
#define main border_unused_main
#include "border_rank.cpp"
#undef main

static void emitKey(ostream& o,Key v){
    for(int j=0;j<nv;j++) o<<((v/unit[j])&127)<<" ";
}

int main(int argc,char**argv){
    assert(argc==3);
    nv=5; prime=13; maxInputWeight=72;
    const int w[]={1,1,3,5,6};
    for(int i=0;i<nv;i++){W[i]=w[i];unit[i]=Key(1)<<(7*(nv-i-1));}
    for(int i=1;i<prime;i++)for(int j=1;j<prime;j++)if(i*j%prime==1)invp[i]=j;
    all.resize(73);given.resize(73);
    ifstream inp(argv[1]);
    int p,n;
    inp>>p>>n;assert(inp && p==13 && n==5);
    const int wanted[]={9,17,18,19,25};
    for(int i=0;i<n;i++){
        int d,l;inp>>d>>l;assert(inp&&d==wanted[i]&&l>0);
        Equation g;
        for(int j=0;j<l;j++){
            int a=d; Key k=0;
            for(int t=1;t<nv;t++){
                int e;inp>>e;assert(e>=0 && e<=d/W[t]);
                a-=W[t]*e;k+=e*unit[t];
            }
            int c;inp>>c;assert(inp&&c>0&&c<13&&a>=0);
            g.emplace_back(k+a*unit[0],c);
        }
        given[d].push_back(move(g));
    }
    ofstream out(argv[2]);assert(out);
    int total=0;
    for(int d=0;d<=72;d++){
        step(d);
        auto& T=all[d];total+=T.freeCount();
        for(Key m:T.keep){out<<"B ";emitKey(out,m);out<<"\n";}
    }
    auto &T=all[72];
    assert(total==14535 && T.freeCount()==1);
    vector<Key> full;enumerate(0,72,0,full);
    int nnz=0;
    for(auto m:full){
        Sum s(1);applyTerm(s,1,T,T.get(m));
        auto x=s[0]%prime;
        if(x){out<<"T ";emitKey(out,m);out<<x<<"\n";nnz++;}
    }
    assert(out&&nnz>0);
    cout<<"basis "<<total<<" moments "<<full.size()<<" nnz "<<nnz<<endl;
    return 0;
}

