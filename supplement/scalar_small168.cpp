// Adapt the common-eigenvector extraction of agent_five/special_w168.cpp
// to the very same 17 equations as the scalar elimination.
// Fixed-b input only. Try to close one nonzero target under c,d,f,h,v,u.
// The products are formed from the original representatives of each chosen
// generator. A row-reduced result is NEVER multiplied without checking the bound.
#define main wfront_pilot
#include "frontplan168.cpp"
#undef main

struct Small {
    int D,N;
    explicit Small(int d):D(d),N(int(labels.size())){}
    vector<V> raw,piv,coordinates;
    vector<int> pos;
    array<vector<V>,6> mats;
    bool reduce(const V&v,V&ans){
        Acc a(N);a.add(v,1);
        for(int k=N-1;k>=0;k--)if(!basis[k].empty())
            if(int c=a.a[k]%13)a.add(basis[k],13-c);
        int n=int(raw.size());
        Acc b(n+1);
        for(int i=0;i<n;i++)if(int c=a.a[pos[i]]%13){
            a.add(piv[i],13-c);b.add(coordinates[i],c);
        }
        for(int k=N-1;k>=0;k--)if(int c=a.a[k]%13){
            assert(basis[k].empty());
            int s=inv[c];
            for(int i=0;i<n;i++)b.a[i]=(13-b.a[i]%13)%13;
            b.a[n]=1;
            raw.push_back(v);
            coordinates.push_back(b.packed(n+1,s));
            piv.push_back(a.packed(N,s));pos.push_back(k);
            ans.assign(n+1,0);ans[n]=1;
            return true;
        }
        ans=b.packed(n);return false;
    }
    bool product(const V&v,int i,V&out){
        Acc a(N);
        for(int k=0;k<int(v.size());k++)if(v[k]){
            K key=labels[k]+unit(i);
            if(wt(key)>D)return false;
            get(key).add(a,v[k]);
        }
        out=a.packed(N);
        return true;
    }
    int close(const V&initial,int cap){
        V u;
        if(!reduce(initial,u))return 0;
        for(int k=0;k<int(raw.size());k++){
            for(int i=0;i<6;i++){
                V v;
                if(!product(raw[k],i,v))return -1;
                reduce(v,u);mats[i].push_back(u);
                if(int(raw.size())>cap)return -2;
            }
        }
        return int(raw.size());
    }
    void dump(ofstream&file,int tag){
        int n=int(raw.size());
        file<<D<<" "<<tag<<" "<<n<<"\n";
        for(int i=0;i<6;i++)for(const auto&row:mats[i]){
            for(int j=0;j<n;j++)file<<(j<int(row.size())?int(row[j]):0)<<" ";
            file<<"\n";
        }
        assert(file);
    }
};
int main(int argc,char**argv){
    assert(argc==6);
    int D=stoi(argv[3]);
    assert(D>=155&&D<=maxD);
    read(argv[1],false);read(argv[2],true);
    ofstream file(argv[5]);assert(file);
    for(int d=0;d<=D;d++){
        step(d);
        if(d>=162&&(d%4==2||d==D)){
            assert(tests.size()==7&&tests.front().first==0);
            Small S(d);int n=S.close(tests.front().second,64);
            cout<<"extraction "<<d<<" "<<n<<endl;
            if(n>=0){
                S.dump(file,stoi(argv[4]));
                return 0;
            }
        }
        if(seconds()>75||labels.size()>3600)return 3;
    }
    return 4;
}
