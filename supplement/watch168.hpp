// Only for the chart h1 * A(0) * d * gamma != 0, weights 1,...,7,13,19.
// These monomials must remain accessible, together with all divisors.
static bool chartMonomial168(Key m) {
    assert(nv==9 && W[0]==1 && W[6]==7 && W[7]==13 && W[8]==19);
    for(int i=1;i<=5;++i)if(m/unit[i]&127)return false;
    return true;
}
static void checkChart168(int d,const Layer& tags,const Layer& coordinates){
    int count=0;
    for(int k=d/19;k>=0;k--)for(int j=(d-19*k)/13;j>=0;j--)
        for(int i=(d-19*k-13*j)/7;i>=0;i--){
            int h=d-19*k-13*j-7*i;
            Key m=unit[0]*h+unit[6]*i+unit[7]*j+unit[8]*k;
            assert(chartMonomial168(m));
            int id=tags.get(m);
            assert(id!=missing);
            if(id>=0 || !coordinates.rep(id).empty()) continue;
            if(!count)cout<<"zero at "<<d<<" exponents (a,v,u,g) "<<h<<" "<<i<<" "<<j<<" "<<k<<endl;
            ++count;
        }
    if(count)unitFound=true;
}
