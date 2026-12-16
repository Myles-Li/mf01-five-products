// Exact mod-p pilot: truncated local multipliers directly, with integer accumulation.
#define main local_rank_parent
#include "border_rank.cpp"
#undef main
int main(int argc,char**argv){
    assert(argc>=2);
    ifstream in(argv[1]);
    int n,m;in>>prime>>n>>m;
    assert(in&&prime>32&&prime<256&&n>0&&m>0);
    for(int i=1;i<prime;i++){
        for(int j=1;j<prime;j++)if(i*j%prime==1)invp[i]=j;
        assert(invp[i]);
    }
    vector<Row> piv(n);
    int rk=0;auto t=chrono::steady_clock::now();
    for(int k=0;k<m;k++){
        int sz=0;in>>sz;assert(in&&sz>0);
        Sum s(n);s.allow(prime);
        int r=0;
        for(int i=0;i<sz;i++){
            int j,b;in>>j>>b;assert(in&&j>=0&&j<n&&0<=b&&b<prime);
            s[j]=b;r=max(r,j);
        }
        for(int j=r;j>=0;--j){
            int c=s[j]%prime;
            if(!c)continue;
            if(!piv[j].empty())add(s,prime-c,piv[j]);
            else{
                piv[j].resize(j+1);
                for(int l=0;l<=j;l++)piv[j][l]=s[l]*invp[c]%prime;
                rk++;break;
            }
        }
    }
    cout<<"rank "<<rk<<" n "<<n<<" time "<<chrono::duration<double>(chrono::steady_clock::now()-t).count()<<endl;
    for(int j=0;j<n;j++)if(piv[j].empty())cout<<j<<" ";
    cout<<endl;
}
