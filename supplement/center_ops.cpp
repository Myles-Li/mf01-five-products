// Build an exact commuting local representation over a small prime.
// No assertion about characteristic zero is obtained from this alone.
#define main border_main
#include "border_rank.cpp"
#undef main
#include <map>
#include <set>
constexpr int width=6;
int wt(Key m){
    int d=0;
    for(int j=0;j<width;j++)d+=int(m/unit[j]%128)*W[j];
    return d;
}
using Sparse=vector<pair<int,int>>;
using Poly=vector<pair<Key,int>>;
struct Node {
    Key m;
    int d;
    int b=-1;
    int epoch=0;
    Row values;
    Sparse R;
    array<int,width> child;
    Node(Key h):m(h),d(wt(h)){child.fill(-1);}
};
vector<Node> nodes;
unordered_map<Key,int> addr;
vector<int> B,smalllead;
vector<Poly> F;
vector<int> tails;
int node(Key m){
    auto it=addr.find(m);
    if(it!=addr.end())return it->second;
    int n=int(nodes.size());
    nodes.emplace_back(m);addr.emplace(m,n);return n;
}
bool has(Key m,int j){return bool((m/unit[j])%128);}
int parent(Key m){int j=0;while(!has(m,j))j++;return j;}
int basis(Key m){
    auto it=addr.find(m);
    return it==addr.end()?-1:nodes[it->second].b;
}
void monomial(int m){
    Node& t=nodes[m];
    assert(t.b<0);
    t.b=(int)B.size();B.push_back(m);
    t.R.clear();t.R.emplace_back(t.b,1);
}
void step_local(int d){
    vector<int> border,heads=smalllead;
    for(int b:B)for(int j=0;j<width;j++){
        if(nodes[b].d+W[j]>d)continue;
        int i=node(nodes[b].m+unit[j]);nodes[b].child[j]=i;
        if(nodes[i].b>=0 || nodes[i].epoch==d)continue;
        nodes[i].epoch=d;border.push_back(i);
    }
    auto later=[](int x,int y){
        if(nodes[x].d!=nodes[y].d)return nodes[x].d>nodes[y].d;
        return nodes[x].m<nodes[y].m;
    };
    sort(border.begin(),border.end(),later);
    for(auto it=border.rbegin();it!=border.rend();++it){
        Node& z=nodes[*it];
        if(z.d==d){
            bool ok=true;
            for(int j=0;j<width;j++)if(has(z.m,j)&&basis(z.m-unit[j])<0)ok=false;
            if(ok)heads.push_back(*it);
        }
        z.values.clear();
    }
    int n=int(heads.size());
    vector<int> done(nodes.size(),0);
    for(int j=0;j<n;j++){
        int i=heads[j];
        nodes[i].values.assign(j+1,0);nodes[i].values[j]=1;done[i]=1;
    }
    auto from=[&](Key m,int j){
        Sum a(n);
        for(auto [k,c]:nodes[addr.at(m-unit[j])].R){
            int b=B[k];
            if(nodes[b].d+W[j]>d)break;
            int i=nodes[b].child[j];
            assert(i>=0);
            if(nodes[i].b<0){
                assert(done[i]);
                if(!nodes[i].values.empty())add(a,c,nodes[i].values);
            }
        }
        return pack(a);
    };
    for(int i:border)if(!done[i]){
        Key m=nodes[i].m;
        for(int j=0;j<width;j++)if(has(m,j) && basis(m-unit[j])<0){
            nodes[i].values=from(m,j);done[i]=1;break;
        }
        assert(done[i]);
    }
    vector<Row> piv(n);
    auto push=[&](Sum a){
        for(int j=0;j<n;j++){
            int c=a[j]%prime;
            if(!c)continue;
            if(piv[j].empty()){
                Row r=pack(a);for(auto& z:r)z=uint8_t((z*invp[c])%prime);
                piv[j]=move(r);return;
            }
            add(a,prime-c,piv[j]);
        }
    };
    // The multiplication paths for each pair of variables on every basis element.
    unordered_map<Key,Row> prev;
    for(int i:border){
        int a=nodes[i].d;
        for(int j=0;j<width;j++)if(a+W[j]<=d){
            Key m=nodes[i].m+unit[j];
            Row v=from(m,j);
            auto it=prev.find(m);
            if(it==prev.end()){
                auto t=addr.find(m);
                if(t!=addr.end() && nodes[t->second].epoch==d){
                    assert(done[t->second]);
                    it=prev.emplace(m,nodes[t->second].values).first;
                }else{prev.emplace(m,move(v));continue;}
            }
            if(v!=it->second){
                Sum r(n);add(r,1,v);add(r,prime-1,it->second);push(move(r));
            }
        }
    }
    vector<int> keep=border;
    for(int i:tails){
        Node& z=nodes[i];
        if(z.d>d || z.b>=0 || done[i])continue;
        z.values=from(z.m,parent(z.m));
        done[i]=1;keep.push_back(i);
    }
    for(auto& f:F){
        Sum a(n);
        for(auto [m,c]:f)if(wt(m)<=d){
            int i=addr.at(m);
            if(nodes[i].b<0){assert(done[i]);add(a,c,nodes[i].values);}
        }
        push(move(a));
    }
    int before=(int)B.size(),old=int(smalllead.size());
    vector<int> free(n,-1);int cnt=0;
    for(int j=0;j<n;j++){
        if(piv[j].empty()){assert(j>=old);free[j]=cnt++;monomial(heads[j]);}
        else if(j>=old)smalllead.push_back(heads[j]);
    }
    vector<Row> lift(n);
    for(int j=n-1;j>=0;j--){
        if(free[j]>=0){lift[j]=Row(free[j]+1);lift[j].back()=1;continue;}
        Sum a(cnt);
        for(int h=j+1;h<(int)piv[j].size();h++)
            if(piv[j][h])add(a,prime-piv[j][h],lift[h]);
        lift[j]=pack(a);
    }
    for(int i:keep){
        Node& z=nodes[i];
        if(z.b>=0)continue;
        Sum a(cnt);
        for(int h=0;h<(int)z.values.size();h++)if(z.values[h])add(a,z.values[h],lift[h]);
        for(int j=0;j<cnt;j++)if(a[j]%prime)z.R.emplace_back(before+j,a[j]%prime);
    }
    if(d>=25)cout<<d<<" new "<<cnt<<" dim "<<B.size()<<" heads "<<n<<" border "<<border.size()<<endl;
}
void save(const string& filename){
    ofstream out(filename);
    out<<prime<<" "<<B.size()<<endl;
    for(int i:B)out<<nodes[i].m<<" ";
    out<<endl;
    for(int i:B)for(int j=0;j<width;j++){
        int h=nodes[i].child[j];
        if(h<0)out<<"0\n";
        else{
            auto& r=nodes[h].R;
            out<<r.size();
            for(auto [a,b]:r)out<<" "<<a<<" "<<b;
            out<<"\n";
        }
    }
    assert(out);
}
int main(int argc,char**argv){
    assert(argc==4);
    ifstream f(argv[1]);int nf;
    f>>prime>>nf;
    assert(f && prime>32 && prime<256);
    for(int j=1;j<prime;j++)for(int k=1;k<prime;k++)if(j*k%prime==1)invp[j]=k;
    for(int i=0;i<width;i++){unit[i]=Key(1)<<(7*i);f>>W[i];}
    int D=stoi(argv[2]);assert(D>0&&D<64);
    set<Key> S;
    for(int i=0;i<nf;i++){
        int n;f>>n;Poly g;
        while(n--){
            Key m;int c;f>>m>>c;
            assert(f && c>=0 && c<prime && m);
            if(!c || wt(m)>D)continue;
            g.emplace_back(m,c);
            while(m){S.insert(m);m-=unit[parent(m)];}
        }
        F.push_back(move(g));
    }
    monomial(node(0));
    for(Key m:S)tails.push_back(node(m));
    auto start=chrono::steady_clock::now();
    for(int k=1;k<=D;k++){
        step_local(k);
        if(chrono::duration<double>(chrono::steady_clock::now()-start).count()>80)return 3;
    }
    save(argv[3]);
    return 0;
}
