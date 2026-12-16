#define main evalMain
#include "fronteval168.cpp"
#undef main
int main(int argc,char**argv){
    assert(argc==4);
    ifstream p(argv[1]);
    int D,m,n,k;p>>D>>m>>n>>k;assert(p);
    vector<Cond> plan(n);
    for(auto&z:plan)p>>z.d>>z.typ>>z.m>>z.pivot;
    int top=stoi(argv[3]);
    int perm[65536]={};
    for(int x=0;x<169;x++)for(int y=0;y<169;y++){
        int u=field(x%13,x/13),v=field(y%13,y/13);
        if(timesE(u,v)==1)perm[u]=v;
    }
    ifstream f(argv[2],ios::binary);assert(f);
    vector<V>A(m);int rank=0,missing=0;
    for(int i=0;i<n+7;i++){
        V t(m);f.read((char*)t.data(),m*2);assert(f);
        if(i<n&&plan[i].d>top)continue;
        Acc a(m);for(int j=0;j<m;j++)a.a[j]=accE(t[j]);
        for(int j=m-1;j>=0;j--)if(int x=valE(a.a[j])){
            if(!A[j].empty()){a.add(A[j],negE(x));continue;}
            assert(perm[x]);A[j]=a.packed(j+1,perm[x]);rank++;
            if(i<n&&plan[i].pivot!=j)missing++;
            break;
        }
        if(i>=n-1)cout<<i<<" "<<rank<<" different "<<missing<<" sec "<<seconds()<<endl;
    }
}
