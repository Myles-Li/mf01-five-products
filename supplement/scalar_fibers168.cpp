// Reduced special fibres calculated from actual polynomial relations.
// Every row is modulo 13. The exceptional prime field values are small.
#define main planMain
#include "frontplan168.cpp"
#undef main
struct Check{
    int n,rank=0,b;
    vector<V> piv;
    vector<V> goals;
    int leading=-1;
    Check(int m,int a):n(m),b(a),piv(m){}
    void reduce(Acc&x,bool goal){
        for(int j=n-1;j>=0;j--)if(int c=x.a[j]%13){
            if(!piv[j].empty())x.add(piv[j],13-c);
            else if(!goal){
                piv[j]=x.packed(j+1,inv[c]);rank++;return;
            }
        }
        if(goal){goals.emplace_back(x.packed(n));goals.back().resize(n);}
    }
    void answer(){
        assert(goals.size()==7);
        int h=n-1;
        while(h>=0&&!goals[0][h])h--;
        cout<<b<<" "<<rank;
        if(h<0){cout<<" excluded"<<endl;return;}
        int g=inv[goals[0][h]];
        vector<int> coords;
        for(int i=1;i<=6;i++){
            int val=g*goals[i][h]%13;
            for(int j=0;j<n;j++)if(goals[0][j]*val%13!=goals[i][j]){val=-1;break;}
            coords.push_back(val);
        }
        cout<<" candidates";for(int v:coords)cout<<" "<<v;cout<<endl;
    }
};
int main(int argc,char**argv){
    assert(argc>=4);
    ifstream file(argv[1]);
    int n,m,t,B,D;file>>n>>m>>t>>B>>D;
    assert(file&&t==7&&D<=200);
    int x;for(int j=0;j<n;j++)file>>x;
    vector<int>w(m),r(n+7);for(auto&j:w)file>>j;for(auto&j:r)file>>j;
    assert(file&&is_sorted(w.begin(),w.end()));
    vector<Check> checks;
    for(int i=3;i<argc;i++){
        int q=stoi(argv[i]);assert(q>=0&&q<13);
        checks.emplace_back(m,q);
    }
    ifstream a(argv[2],ios::binary);
    vector<V> terms(D/2+1);
    for(int i=0;i<n+7;i++){
        for(int k=0;2*k<=r[i];k++){
            int len=int(upper_bound(w.begin(),w.end(),r[i]-2*k)-w.begin());
            auto&z=terms[k];z.assign(pad(len),0);
            if(len)a.read((char*)z.data(),len);assert(a);
            for(int v:z)assert(v<13);
        }
        for(auto&h:checks){
            Acc row(m);
            for(int k=0,s=1;2*k<=r[i];k++,s=s*h.b%13)row.add(terms[k],s);
            h.reduce(row,i>=n);
        }
    }
    assert(a.peek()==EOF);
    for(auto&h:checks)h.answer();
    return 0;
}
