// MF-01 char13 parallel chart, expansion in s=b-2. Seven targets,
// 771x855 (+ one dummy) exact elimination, including an explicit nonpivot test.
// Adapted from agent_cross/q4_170/series.cpp (AVX2 arithmetic).
#define main presentation_main
#include "present.cpp"
#undef main
constexpr int n=772, m=856, nPad=(m+31)&~31, blocks=nPad/32, delays=40, rhsN=7;
using Row=array<int,nPad>;
using Block=array<array<Byte,nPad>,delays>;
struct Pair {Word val[7];};
using Joined=array<Pair,nPad/2>;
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
    for(int pass=0;pass<2;pass++)for(int i=0;i<d;++i)for(int j=d-1;j>=i;--j)for(int k=0;k<m;k+=32){
        auto p=(__m256i*)(x[j].data()+k);
        auto a=_mm256_add_epi8(_mm256_loadu_si256(p),_mm256_loadu_si256((__m256i*)(x[j+1].data()+k)));
        _mm256_storeu_si256(p,_mm256_min_epu8(a,_mm256_sub_epi8(a,mod)));
    }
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
        for(int i=0;i<n;++i)if(i!=j)if(int a=A[i][j]%13)axpy(A[i].data(),row.data(),2*nPad,13-a);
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
using V6=array<array<Word,nPad>,7>;
void chunk(V6&acc,int pos,const Pair*src,const Byte *x,int count){
    __m256i a[7],b[7];
    for(int i=0;i<7;++i){
        a[i]=_mm256_loadu_si256((const __m256i*)(acc[i].data()+pos));
        b[i]=_mm256_loadu_si256((const __m256i*)(acc[i].data()+pos+16));
    }
    for(int k=0;k<count;k++,src++,x+=64){
        auto l=_mm256_loadu_si256((const __m256i*)x);
        auto h=_mm256_loadu_si256((const __m256i*)(x+32));
#define MAC(I) {auto y=_mm256_set1_epi16(short(src->val[I]));a[I]=_mm256_add_epi16(a[I],_mm256_maddubs_epi16(l,y));b[I]=_mm256_add_epi16(b[I],_mm256_maddubs_epi16(h,y));}
        MAC(0) MAC(1) MAC(2) MAC(3) MAC(4) MAC(5) MAC(6)
#undef MAC
    }
    for(int i=0;i<7;i++){
        _mm256_storeu_si256((__m256i*)(acc[i].data()+pos),norm13(a[i]));
        _mm256_storeu_si256((__m256i*)(acc[i].data()+pos+16),norm13(b[i]));
    }
}
void mul(const Packed&P,const Joined*last[delays],int lo,int hi,V6&y,int start=0){
    for(int i=start;i<blocks;i++)for(int j=lo;j<=hi;j++){
        auto&s=P.A[i][j];
        for(int k=s.b;k<n;k+=416){
            int count=min(n-k,416);
            chunk(y,32*i,last[j]->data()+k/2,s.mem.data()+(k-s.b)*32,count/2);
        }
    }
}
void pairs(const V6&y,Joined&v){
    for(int j=0;j<nPad/2;j++)for(int i=0;i<7;i++){
        assert(y[i][2*j]<13&&y[i][2*j+1]<13);
        v[j].val[i]=Word(y[i][2*j]+256*y[i][2*j+1]);
    }
}

template<class T> T get(ifstream&file){T x{};file.read((char*)&x,sizeof(x));assert(file);return x;}
void build(Packed&P,Packed&Q,vector<Block>&b,Matrix0&C){
    vector<Block> mat(n);
    vector<int>col(m),wr(n),wc(m);
    int dw=0;
    ifstream gain("gain.txt");int pos,gwt,geq,pivot;Key gkey;
    gain>>pos>>gwt>>geq>>gkey>>pivot;
    assert(gain&&gwt<=78&&pivot>=0&&pivot<855);
    int H[770];for(auto&x:H){gain>>x;assert(gain&&x>=0&&x<13);}
    for(int pass=0;pass<2;pass++){
        int first=pass?300:0,last=pass?855:300;
        ifstream f("mat"+to_string(first)+".bin",ios::binary);
        for(int h:{78,2,855,770,first,last})assert(get<int>(f)==h);
        vector<int>idx,complement(m,1);
        for(int j=0;j<770;j++){
            int x=get<int>(f);assert(0<=x&&x<855&&complement[x]);
            idx.push_back(x);complement[x]=0;
        }
        for(int j:{pivot,855}){assert(complement[j]);idx.push_back(j);complement[j]=0;}
        sort(idx.begin(),idx.end());
        for(int j=0;j<m;j++)if(complement[j])idx.push_back(j);
        for(int j=0;j<m;j++){
            if(pass)assert(col[idx[j]]==j);
            col[idx[j]]=j;
        }
        auto start=f.tellg();
        wr[770]=wr[771]=78;
        for(int i=0;i<770;i++){
            int w=get<int>(f);if(pass)assert(wr[i]==w);
            wr[i]=w;int sz=get<int>(f);assert(sz>=0);f.seekg(sz,ios::cur);
        }
        int width[79];
        for(int j=0;j<79;j++)width[j]=max(0,min(get<int>(f),last)-first);
        dw=0;for(int x:wr)dw+=x;
        wc[col[855]]=78;dw-=78;
        mat[771][0][col[855]]=1;
        for(int j=0;j<855;j++){
            int w=wt(get<Key>(f));int k=col[j];
            if(pass)assert(wc[k]==w);
            wc[k]=w;if(k<n)dw-=w;
        }
        assert(get<int>(f)==2);auto rhs=f.tellg();
        auto read=[&](Block&x,int w){
            assert(get<int>(f)==w);int sz=get<int>(f);
            for(int l=0;2*l<=w;l++){
                int d=w-2*l;
                vector<Byte>a(pad(width[d]));sz-=int(a.size());
                if(!a.empty())f.read((char*)a.data(),a.size());
                assert(f);for(int j=0;j<width[d];j++){
                    int k=col[first+j];assert(wc[k]<=d&&a[j]<13);
                    x[l][k]=a[j];
                }
            }
            assert(sz==0);
        };
        f.seekg(start);
        for(int i=0;i<770;i++)read(mat[i],wr[i]);
        f.seekg(rhs);
        for(int i=0;i<7;i++)read(b[i],38+(i?W[i-1]:0));
        assert(f.peek()==EOF);
        f.close();f.open("extra"+to_string(first)+".bin",ios::binary);
        for(int i=0;;i++){
            int eq=get<int>(f);Key key=get<Key>(f);
            if(eq==geq&&key==gkey){assert(i==0||i==pos);break;}
            assert(i<pos);get<int>(f);int sz=get<int>(f);
            assert(sz>=0);f.seekg(sz,ios::cur);
        }
        read(mat[770],gwt);
    }
    assert(is_sorted(wr.begin(),wr.end()));
    cout<<"weight difference "<<dw<<" determinant degree <= "<<dw/2<<endl;
    size_t bytes=0;
    for(int j=0;j<blocks;j++){
        int low=*min_element(wc.begin()+32*j,wc.begin()+min(m,32*j+32));
        for(int k=1;k<delays;k++){
            auto&s=P.A[j][k];s.init(int(lower_bound(wr.begin(),wr.end(),low+2*k)-wr.begin()));
            bytes+=s.mem.size();
        }
        Q.A[j][0].init(0);
    }
    cout<<"packed bytes "<<bytes<<endl;
    for(int i=0;i<n;i++)shift(mat[i],wr[i]/2,nPad);
    for(int l=0;l<delays;l++)for(int j=0;j<m;j++){
        int x=mat[770][l][j];for(int i=0;i<770;i++)x+=(13-H[i])*mat[i][l][j];
        if(!l){assert(x%13==0);continue;}
        mat[770][l-1][j]=Byte(x%13);
        assert(x%13==0||2*(l-1)+wc[j]<=76);
    }
    mat[770].back().fill(0);
    for(int i=0;i<n;i++){
        auto&x=mat[i];
        copy_n(x[0].data(),n,C[i].data());
        for(int j=0;j<blocks;j++){
            for(int k=1;2*k<=wr[i];k++)P.A[j][k].insert(i,x[k].data()+j*32,true);
            Q.A[j][0].insert(i,x[0].data()+j*32,true);
        }
    }
    for(int i=0;i<7;i++)shift(b[i],(38+(i?W[i-1]:0))/2,nPad);
    auto D=invert(C);
    for(int j=0;j<blocks;j++){
        auto&s=P.A[j][0];s.init(0);
        for(int i=0;i<n;i++)s.insert(i,D[i].data()+32*j,false);
    }
}
#ifndef VERIFY_ALL
int main(int argc,char**argv){
    assert(argc==2);
    int terms=stoi(argv[1]);assert(terms>0&&terms<=25000);
    auto start=Clock::now();
    auto elapsed=[&](){return chrono::duration<double>(Clock::now()-start).count();};
    Packed P,Q;vector<Block>b(7);Matrix0 C(n,vector<Byte>(nPad));
    build(P,Q,b,C);
    cout<<"startup "<<elapsed()<<endl;
    vector<Joined>ring(delays);
    const Joined*ptr[delays]={};
    ofstream out("vseries.bin",ios::binary);
    array<Byte,(n/2)*7>buffer;
    for(int k=0;k<terms;k++){
        V6 y={};
        if(k<delays)for(int i=0;i<7;i++)copy_n(b[i][k].data(),m,y[i].data());
        for(int i=1;i<delays;i++)ptr[i]=&ring[(k+delays-i)%delays];
        mul(P,ptr,1,min(k,delays-1),y);
        Joined tmp;pairs(y,tmp);ptr[0]=&tmp;
        V6 v={};mul(P,ptr,0,0,v);
        pairs(v,ring[k%delays]);
        ptr[0]=&ring[k%delays];V6 test=y;
        mul(Q,ptr,0,0,test,n/32);
        for(int i=0;i<7;i++)for(int j=n;j<m;j++)if(test[i][j]){
            cerr<<"nonpivot error "<<k<<" "<<i<<" "<<j<<endl;return 1;
        }
        if(k<2||k==48||k==terms-1){
            for(int i=0;i<7;i++)for(int j=0;j<n;j++){
                int a=0;for(int l=0;l<n;l++)a+=v[i][l]*C[l][j];
                assert(a%13==y[i][j]);
            }
        }
        for(int j=0;j<n/2;j++)for(int i=0;i<7;i++)buffer[j*7+i]=Byte(v[i][2*j]+16*v[i][2*j+1]);
        out.write((const char*)buffer.data(),buffer.size());assert(out);
        if(k%2000==1999||k<400&&k%100==99)cout<<k+1<<" terms "<<elapsed()<<endl;
    }
    cout<<"nonpivot checks passed "<<terms<<" terms "<<elapsed()<<endl;return 0;
}
#else
// Direct all-column check. No series or interpolated coordinates are
// read from discovery. The only proposed data are path, gain, final.coeff.
int main(){
    auto start=Clock::now();
    auto elapsed=[&](){return chrono::duration<double>(Clock::now()-start).count();};
    Packed P,Q;vector<Block>b(7);Matrix0 C(n,vector<Byte>(nPad));
    build(P,Q,b,C);
    constexpr int terms=6500,N=12111,bound=6389;
    ifstream file("final.coeff",ios::binary);
    vector<Vec>coeff(14,Vec(N));
    for(auto&v:coeff){
        file.read((char*)v.data(),N);assert(file);
        for(int k=0;k<N;k++)assert(v[k]<13&&(k<=bound||v[k]==0));
    }
    assert(file.peek()==EOF);
    vector<Joined>ring(delays);
    const Joined*ptr[delays]={};
    int deg=-1;
    for(int k=0;k<terms;k++){
        V6 y={};
        for(int i=0;i<7;i++){
            for(int l=max(0,k-N+1);l<=min(k,delays-1);l++){
                int a=coeff[i?i+1:0][k-l];
                if(a)axpy(y[i].data(),b[i][l].data(),nPad,a);
                if(i&&coeff[i+7][k-l])axpy(y[i].data(),b[0][l].data(),nPad,13-coeff[i+7][k-l]);
            }
            for(auto&z:y[i])z%=13;
        }
        for(int i=1;i<delays;i++)ptr[i]=&ring[(k+delays-i)%delays];
        mul(P,ptr,1,min(k,delays-1),y);
        Joined tmp;pairs(y,tmp);ptr[0]=&tmp;
        V6 v={};mul(P,ptr,0,0,v);
        for(auto&r:v)for(int j=0;j<nPad;j++)if(r[j]){assert(j<n);deg=k;}
        pairs(v,ring[k%delays]);
        ptr[0]=&ring[k%delays];
        mul(Q,ptr,0,0,y);
        for(auto&r:y)for(auto z:r)assert(z==0);
        if(k%4000==3999)cout<<k+1<<" terms "<<elapsed()<<endl;
    }
    assert(deg>=0&&deg+delays<=terms&&bound+delays<=terms);
    cout<<"verified all columns, multiplier degree "<<deg<<", elapsed "<<elapsed()<<endl;
    return 0;
}
#endif

