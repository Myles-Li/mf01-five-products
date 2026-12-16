// Compressed homogeneous span of all multiples of a chosen polynomial.
// A pivot relation in layer d is used only as an equality modulo the input ideal.
#include <unordered_set>
struct Relative {
    unordered_map<Key,int> index;
    vector<Key> kept; vector<Row> image;
};
static vector<Relative> rel;
static ofstream relout;
static Equation start_poly;
static int first_image;
void image_init(string path,string out){
    ifstream f(path);
    int p0,len;
    f>>p0>>first_image>>len;
    assert(f&&p0==prime&&first_image>0&&first_image<=maxInputWeight+120&&len>0);
    maxInputWeight=max(maxInputWeight,first_image);
    for(int j=0;j<len;j++){
        Key m=0;int d=0,c;
        for(int i=0;i<nv;i++){
            int h;f>>h;assert(h>=0&&h<128);m+=unit[i]*h;d+=h*W[i];
        }
        f>>c;assert(f&&c>0&&c<prime&&d==first_image);start_poly.emplace_back(m,c);
    }
    rel.resize(all.size());relout.open(out);assert(relout);
    relout<<prime<<" "<<nv<<" "<<first_image<<"\n";
}
void image_step(int d,const Layer& tags,const Layer& V){
    if(d<first_image)return;
    auto& target=rel[d];
    vector<Key> trial;
    if(d==first_image)trial.push_back(0);
    else for(int i=0;i<nv;i++)if(d-W[i]>=first_image){
        for(Key a:rel[d-W[i]].kept){
            Key m=a+unit[i];
            // Use the first divisor only. Every proper divisor must be kept.
            bool ok=true;
            for(int j=0;j<nv;j++)if((m/unit[j])%128){
                if(j<i || (j>i && !rel[d-W[j]].index.count(m-unit[j]))){ok=false;break;}
            }
            if(ok)trial.push_back(m);
        }
    }
    sort(trial.begin(),trial.end(),greater<Key>());
    int n=V.freeCount();
    vector<Row> piv(n),comb(n);
    vector<vector<int>> ids(nv);
    for(int j=0;j<nv;j++)if(d-W[j]>=first_image){
        auto& prev=all[d-W[j]];
        for(Key x:prev.keep){
            int tag=tags.get(x+unit[j]);assert(tag!=missing);ids[j].push_back(tag);
        }
    }
    int rank=0;
    relout<<d<<" "<<trial.size()<<"\n";
    for(Key m:trial){
        Sum a(n);
        if(d==first_image){
            for(auto [x,c]:start_poly){
                int t=tags.get(x);assert(t!=missing);applyTerm(a,c,V,t);
            }
        }else{
            int i=0;while(i<nv&&!((m/unit[i])%128))i++;
            assert(i<nv);
            const Relative& P=rel[d-W[i]];
            auto& v=P.image[P.index.at(m-unit[i])];
            for(int j=0;j<int(v.size());j++)if(v[j])applyTerm(a,v[j],V,ids[i][j]);
        }
        Row raw=pack(a);
        Sum c(rank+1);c[rank]=1;c.bound=1;
        int k=n-1;
        for(;k>=0;k--){
            int v=a[k]%prime;
            if(!v)continue;
            if(piv[k].empty())break;
            add(a,prime-v,piv[k]);add(c,prime-v,comb[k]);
        }
        for(int i=0;i<nv;i++)relout<<m/unit[i]%128<<" ";
        if(k>=0){
            int b=invp[a[k]%prime];
            piv[k]=pack(a);comb[k]=pack(c);
            for(auto& v:piv[k])v=uint8_t(v*b%prime);
            for(auto& v:comb[k])v=uint8_t(v*b%prime);
            assert(comb[k].back()==b);
            relout<<"1\n";
            target.kept.push_back(m);target.index.emplace(m,rank++);
            target.image.push_back(move(raw));
        }else{
            relout<<"0";assert(c[rank]%prime==1);
            for(int i=0;i<rank;i++)relout<<" "<<(prime-c[i]%prime)%prime;
            relout<<"\n";
        }
    }
    int other=0;
    for(Key m:target.kept)if(m<unit[0])other++;
    cout<<"im "<<d<<" rank "<<rank<<" not_divisible "<<other<<" tried "<<trial.size()<<endl;
    relout.flush();
    if(d-first_image>=W[nv-1])vector<Row>().swap(rel[d-W[nv-1]].image);
}
