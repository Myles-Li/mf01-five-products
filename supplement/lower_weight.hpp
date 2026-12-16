// Divide *whole relations* only by variables known to be nonzero on this chart.
// Input weights have W[0] = 1. Each pivot expresses a homogeneous equality.
// The original argument of border_rank.cpp never divides by a variable.
static int resumeWeight, nlower, nadded;
static bool unitFound;
// Search only in the declared chart with e*g != 0. All inspected rows
// are actual reductions, never an inference from dimensions.
static bool testEG=false;
static int divideIndex=0;
static void arrange(vector<Key>& mons){
    if(!divideIndex)return;
    const auto factor=unit[divideIndex];
    sort(mons.begin(),mons.end(),[factor](Key x,Key y){
        int i=int(x/factor&127),j=int(y/factor&127);
        return i==j?x>y:i>j;
    });
}
static void inspectEG(int d,const Layer& L){
    if(!testEG || d>maxInputWeight)return;
    assert(nv==7 && W[5]==5 && W[6]==6 && W[0]==1);
#ifdef READ_PAIR
    if(d==12 && L.freeCount()==2){
        auto printPair=[&](Key key){
            int tag=L.get(key);
            assert(tag!=missing);
            if(tag>=0){assert(tag<2);cout<<" "<<(1-tag)<<" "<<tag;return;}
            const Row& row=L.rep(tag);
#ifdef INLINE_PACK
            assert(row.size()<=1);
            int x=row.empty()?0:row[0];
            assert((x&15)<prime && (x>>4)<prime);
            cout<<" "<<(x&15)<<" "<<(x>>4);
#else
            assert(row.size()<=2);
            cout<<" "<<(row.empty()?0:int(row[0]))<<" "<<(row.size()<2?0:int(row[1]));
#endif
        };
        cout<<"pair "<<d;
        for(auto k:L.keep)for(int i=0;i<nv;i++)cout<<" "<<((k/unit[i])&127);
        printPair(d*unit[0]);
        for(int i=1;i<nv;i++)printPair((d-W[i])*unit[0]+unit[i]);
        for(int i=1;i<nv;i++)for(int j=i;j<nv;j++)
            printPair((d-W[i]-W[j])*unit[0]+unit[i]+unit[j]);
        cout<<endl;
    }
#endif
#ifdef READ_POINT
    if(d>=6 && L.freeCount()==1){
        auto one=[&](Key key){
            int tag=L.get(key);
            assert(tag!=missing);
            if(tag>=0){assert(tag==0);return 1;}
            const Row& row=L.rep(tag);
            assert(row.size()<=1);
            return row.empty()?0:int(row[0]);
        };
        int denom=one(unit[0]*d);
        if(!denom){
            cout<<"zero power of z at weight "<<d<<endl;
            unitFound=true;return;
        }
        cout<<"point at weight "<<d;
        for(int i=1;i<nv;i++){
            int num=one(unit[i]+unit[0]*(d-W[i]));
            cout<<" "<<(num*invp[denom])%prime;
        }
        cout<<endl;
    }
#endif
    for(int b=1;b*6<=d;b++) for(int a=0;a*5+b*6<=d;a++){
        int z=d-a*5-b*6;
        int tag=L.get(z*unit[0]+a*unit[5]+b*unit[6]);
        assert(tag!=missing);
        if(tag<=-2 && L.rep(tag).empty()){
            cout<<"zero monomial exponents z,e,g "<<z<<" "<<a<<" "<<b<<endl;
            unitFound=true;
            return;
        }
    }
}
static void lower(int d,const Layer& L,const vector<Row>& piv){
    for(int j=0;j<int(piv.size());++j) if(!piv[j].empty()){
        Key lead=L.keep[j];
        Key factor=unit[divideIndex];
        int amount=keyExponent(lead,divideIndex);
        if(!amount)continue;
        int target=d-amount*W[divideIndex];
#ifdef FIRST_TWO168
        assert(target>=0 && W[0]==2 && piv[j][j]==1);
#else
        assert(target>=0 && W[0]==1 && piv[j][j]==1);
#endif
#ifdef TARGET_LIMIT
        // Bounded sub-selection only. Dropping a row weakens the certificate search.
        if(target>TARGET_LIMIT || (target>25 && nadded>1700000))continue;
#endif
        nlower++;
        if(!target){
            assert(j==0 && lead==amount*factor);
            if(divideIndex)cout<<"variable "<<divideIndex<<" ";
            cout<<"unit at weight "<<d<<endl;
            unitFound=true;
            return;
        }
        resumeWeight=min(resumeWeight,target);
        Equation row;
        for(int k=0;k<=j;k++)if(piv[j][k]){
            assert(keyExponent(L.keep[k],divideIndex)>=amount);
            row.emplace_back(L.keep[k]-amount*factor,piv[j][k]);
        }
#ifdef REPORT168
        if(target<=REPORT168){
            cout<<"derived "<<target<<" "<<row.size();
            for(auto [mon,c]:row)cout<<" "<<mon<<" "<<c;
            cout<<endl;
        }
#endif
        nadded+=int(row.size());
        given[target].push_back(move(row));
        maxInputWeight=max(maxInputWeight,target);
    }
}

