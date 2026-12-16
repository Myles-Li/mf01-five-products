// Boundary a=0 after proving b, v, u, gamma all nonzero.
static bool chartMonomial168(Key m){
    assert(nv==8&&W[0]==2&&W[5]==7&&W[6]==13&&W[7]==19);
    for(int i=1;i<=4;i++)if((m/unit[i])&127)return false;
    return true;
}
static void checkChart168(int d,const Layer& tags,const Layer& coordinates){
    for(int k=d/19;k>=0;k--)for(int j=(d-19*k)/13;j>=0;j--)
        for(int i=(d-19*k-13*j)/7;i>=0;i--){
            int n=d-19*k-13*j-7*i;
            if(n%2)continue;
            Key m=unit[0]*(n/2)+unit[5]*i+unit[6]*j+unit[7]*k;
            assert(chartMonomial168(m));
            int id=tags.get(m);
            assert(id!=missing);
            if(id>=0 || !coordinates.rep(id).empty()) continue;
            cout<<"zero at "<<d<<" exponents (b,v,u,g) "<<n/2<<" "<<i<<" "<<j<<" "<<k<<endl;
            unitFound=true;
            return;
        }
}
