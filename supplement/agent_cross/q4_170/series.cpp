// Low-priority, single-thread pilot for exact series of b_F B^{-1} modulo 13.
// B(6) is invertible. No other specialization or rank assumption is used here.
#define ONLY_MATRIX
#include "polymat.cpp"
constexpr int n=2046, nPad=(n+31)&~31, blocks=nPad/32, delays=38, rhsN=6;
using Row=array<int,nPad>;
using Block=array<array<Byte,nPad>,delays>;
struct Pair {Word val[6];};
using Vec=array<Pair,nPad/2>;
struct Slab {
    int b=-1;vector<Byte> mem;
    void init(int first){
        assert(b==-1&&first>=0&&first<=n);
        b=first&~1;
        mem.resize((n-b)*32);
    }
    void insert(int row,const Byte* x,bool neg){
        if(row<b){for(int i=0;i<32;++i)assert(!x[i]);return;}
        Byte*p=mem.data()+((row-b)>>1)*64+(row&1);
        for(int j=0;j<32;j++)p[2*j]=neg&&x[j]?Byte(13-x[j]):x[j];
    }
};
struct Packed {Slab A[blocks][delays];};
void shift(Block& x,int d,int m){
    assert(d<delays&&(m%32)==0);
    const auto mod=_mm256_set1_epi8(13);
    for(int pass=0;pass<6;pass++)for(int i=0;i<d;++i)for(int j=d-1;j>=i;--j)for(int k=0;k<m;k+=32){
        auto p=(__m256i*)(x[j].data()+k);
        auto a=_mm256_add_epi8(_mm256_loadu_si256(p),_mm256_loadu_si256((__m256i*)(x[j+1].data()+k)));
        _mm256_storeu_si256(p,_mm256_min_epu8(a,_mm256_sub_epi8(a,mod)));
    }
}
void evalrow(const V&r,const vector<int>&cols,Block& x){
    memset(&x,0,sizeof(Block));
    int off=0;
    for(int j=0;2*j<=r.w;j++){
        const int m=r.w-2*j;
        for(int k=0;k<n&&cols[k]<dim[m];k++)x[j][k]=r.val[off+cols[k]];
        off+=width(m);
    }
    assert(off==int(r.val.size()));
    shift(x,r.w/2,nPad);
}
vector<V> targets(Matrix&M){
    ifstream in(dir+"six.txt");assert(in);
    vector<V> out;
    for(int j=0;j<6;j++){
        int w,n0;in>>w>>n0;assert(in&&n0>0);
        Acc y(w);
        while(n0--){
            int i,z,d,h,k,a;in>>i>>z>>d>>h>>k>>a;
            assert(in&&k>=0&&a>0&&a<13);
            int v=key(i,z,d,h);int l=wt(v);
            V x;x.w=l;x.unit=M.pos.at(v);
            y.add(x,k,a);
        }
        V v;y.write(v);
        for(int j=0;j<16;j++)v=M.apply(0,v);
        out.push_back(move(v));
    }
    return out;
}
using Matrix0=vector<vector<Byte>>;
Matrix0 invert(const Matrix0&C){
    vector<vector<Word>> A(n,vector<Word>(2*nPad));
    for(int i=0;i<n;++i){
        for(int j=0;j<n;++j)A[i][j]=C[i][j];
        A[i][i+nPad]=1;
    }
    int det=1;vector<Byte>row(2*nPad);
    for(int j=0;j<n;++j){
        if(j%364==0)for(auto&v:A)for(auto&x:v)x%=13;
        int k=j;
        while(k<n&&A[k][j]%13==0)k++;
        assert(k<n);
        if(k!=j){A[j].swap(A[k]);det=13-det;}
        int v=A[j][j]%13;
        det=det*v%13;
        for(int t=0;t<2*nPad;t++)row[t]=Byte(A[j][t]=Word(A[j][t]%13*inv[v]%13));
        for(int i=0;i<n;++i)if(i!=j)if(int a=A[i][j]%13)ax(A[i].data(),row.data(),2*nPad,13-a);
    }
    Matrix0 result(n,vector<Byte>(nPad));
    for(int i=0;i<n;++i)for(int j=0;j<n;++j){
        assert(A[i][j]%13==int(i==j));
        result[i][j]=Byte(A[i][j+nPad]%13);
    }
    cout<<"sorted determinant "<<det<<endl;return result;
}
inline __m256i norm13(__m256i v){
    auto q=_mm256_mulhi_epu16(v,_mm256_set1_epi16(5041));
    auto p=_mm256_set1_epi16(13);
    auto r=_mm256_sub_epi16(v,_mm256_mullo_epi16(q,p));
    return _mm256_min_epu16(r,_mm256_sub_epi16(r,p));
}
using V6=array<array<Word,nPad>,6>;
void chunk(V6&acc,int pos,const Pair*src,const Byte *x,int count){
    __m256i a[6],b[6];
    for(int i=0;i<6;++i){
        a[i]=_mm256_loadu_si256((const __m256i*)(acc[i].data()+pos));
        b[i]=_mm256_loadu_si256((const __m256i*)(acc[i].data()+pos+16));
    }
    for(int k=0;k<count;k++,src++,x+=64){
        auto l=_mm256_loadu_si256((const __m256i*)x);
        auto h=_mm256_loadu_si256((const __m256i*)(x+32));
#define MAC(I) {auto y=_mm256_set1_epi16(short(src->val[I]));a[I]=_mm256_add_epi16(a[I],_mm256_maddubs_epi16(l,y));b[I]=_mm256_add_epi16(b[I],_mm256_maddubs_epi16(h,y));}
        MAC(0) MAC(1) MAC(2) MAC(3) MAC(4) MAC(5)
#undef MAC
    }
    for(int i=0;i<6;i++){
        _mm256_storeu_si256((__m256i*)(acc[i].data()+pos),norm13(a[i]));
        _mm256_storeu_si256((__m256i*)(acc[i].data()+pos+16),norm13(b[i]));
    }
}
void mul(const Packed&P,const Vec*last[delays],int lo,int hi,V6&y){
    for(int i=0;i<blocks;i++)for(int j=lo;j<=hi;j++){
        auto&s=P.A[i][j];
        for(int k=s.b;k<n;k+=416){
            int count=min(n-k,416);
            chunk(y,32*i,last[j]->data()+k/2,s.mem.data()+(k-s.b)*32,count/2);
        }
    }
}
void pairs(const V6&y,Vec&v){
    for(int j=0;j<nPad/2;j++)for(int i=0;i<6;i++){
        assert(y[i][2*j]<13&&y[i][2*j+1]<13);
        v[j].val[i]=Word(y[i][2*j]+256*y[i][2*j+1]);
    }
}
void build(Packed&P,Matrix&M,vector<Block>&b,Matrix0&C){
    auto f=fopen((dir+"poly.bin").c_str(),"rb");assert(f);
    auto bs=getv<int>(f),cols=getv<int>(f);
    assert(int(cols.size())==n&&bs==M.basis);sort(cols.begin(),cols.end());
    ifstream order(dir+"path_6.txt");vector<int> wr;
    for(int i=0;i<n;i++){
        int d,j,h,k;order>>d>>j>>h>>k;assert(order);wr.push_back(d);
    }
    size_t size=0;
    for(int j=0;j<blocks;j++)for(int k=1;k<delays;k++){
        int w=wt(bs[cols[32*j]])+2*k;
        auto&s=P.A[j][k];
        s.init(int(lower_bound(wr.begin(),wr.end(),w)-wr.begin()));
        size+=s.mem.size();
    }
    cout<<"packed bytes "<<size<<endl;
    for(int i=0;i<n;i++){
        int d=get<int>(f);assert(d==wr[i]);auto v=getrep(f,d);
        Block x;evalrow(v,cols,x);
        copy_n(x[0].data(),n,C[i].data());
        for(int j=0;j<blocks;j++)for(int k=1;2*k<=d;k++)P.A[j][k].insert(i,x[k].data()+j*32,true);
    }
    assert(fgetc(f)==EOF&&fclose(f)==0);
    auto rhs=targets(M);
    for(int i=0;i<6;i++)evalrow(rhs[i],cols,b[i]);
    auto D=invert(C);
    for(int j=0;j<blocks;j++){
        auto&s=P.A[j][0];s.init(0);
        for(int i=0;i<n;i++)s.insert(i,D[i].data()+32*j,false);
    }
}
int main(int argc,char**argv){
    assert(argc==2);int terms=stoi(argv[1]);assert(terms>0&&terms<=59534);
    auto time=[](Clock::time_point t){return chrono::duration<double>(Clock::now()-t).count();};
    auto start=Clock::now();
    Packed P;vector<Block>b(6);Matrix0 C(n,vector<Byte>(nPad));
    {Matrix M(75);build(P,M,b,C);}
    cout<<"startup "<<time(start)<<endl;
    vector<Vec> ring(delays);
    const Vec*ptr[delays]={};
    constexpr int size=n*3;
    bool save=terms>500;
    auto name=dir+"vseries.bin";
    FILE*f=nullptr;array<Byte,size> buf;int from=0;
    if(save){
        f=fopen(name.c_str(),"rb+");
        if(!f)f=fopen(name.c_str(),"wb+");
        assert(f);
        assert(fseek(f,0,SEEK_END)==0);
        long length=ftell(f);assert(length>=0&&length<=long(size*terms));
        from=int(length/size);
        int first=max(0,from-delays);
        assert(fseek(f,first*size,SEEK_SET)==0);
        for(int k=first;k<from;k++){
            assert(fread(buf.data(),1,size,f)==size_t(size));
            for(int l=0;l<n/2;l++)for(int i=0;i<6;i++){
                Byte x=buf[l*6+i];
                assert(x%16<13&&x/16<13);
                ring[k%delays][l].val[i]=Word((x%16)+256*(x/16));
            }
        }
        assert(fseek(f,from*size,SEEK_SET)==0);
        cout<<"resuming "<<from<<endl;
    }
    auto base=Clock::now();
    for(int k=from;k<terms;k++){
        V6 y={};
        if(k<delays)for(int i=0;i<6;i++)copy_n(b[i][k].data(),n,y[i].data());
        for(int i=1;i<delays;i++)ptr[i]=&ring[(k+delays-i)%delays];
        mul(P,ptr,1,min(k,delays-1),y);
        Vec tmp;pairs(y,tmp);ptr[0]=&tmp;
        V6 v={};mul(P,ptr,0,0,v);
        pairs(v,ring[k%delays]);
        if(save){
            for(int l=0;l<n/2;l++)for(int i=0;i<6;i++)
                buf[l*6+i]=Byte(v[i][2*l]+16*v[i][2*l+1]);
            assert(fwrite(buf.data(),1,size,f)==size_t(size));
            if(k%500==499)assert(fflush(f)==0);
        }
        if(k==from||k==1||k==48||k==terms-1){
            for(int i=0;i<6;i++)for(int j=0;j<n;j++){
                int a=0;for(int l=0;l<n;l++)a+=v[i][l]*C[l][j];
                assert(a%13==y[i][j]);
            }
        }
        if(k%500==499||k<300&&k%50==49)cout<<k+1<<" terms sample "<<v[0][0]<<" time "<<time(base)<<" total "<<time(start)<<endl;
    }
    if(f)assert(fclose(f)==0);
    cout<<"complete "<<terms<<" time "<<time(base)<<" total "<<time(start)<<endl;
    return 0;
}
