// Verify polynomial membership on ALL 2342 columns. No numerical ranks,
// series search file, scalar probes, boundary multiplicities or 1-parameter
// generic fiber argument are used. Output rows of the multipliers are discarded.
#define ONLY_MATRIX
#include "polymat.cpp"
constexpr int n=2046,M=2342,pad=2368,colpad=2048,kmax=37,smax=29795,last=29758;
constexpr int ncoeff=29767;
struct Tile {
    int first;
    vector<Byte> bytes;
    void init(int row){
        first=(row/2)*2;
        assert(first>=0&&first<=n);
        bytes.resize((n-first)*32);
    }
    void insert(int row,const Byte* src){
        if(row<first){for(int j=0;j<32;j++)assert(src[j]==0);return;}
        assert(row<n);
        Byte* p=bytes.data()+((row-first)/2)*64+(row&1);
        for(int j=0;j<32;j++){assert(src[j]<13);p[2*j]=src[j];}
    }
};
struct Packed {Tile data[kmax+1][pad/32];};
struct Pair{Word x[6];};
using PackedRow=array<Pair,n/2>;
using Six=array<array<Word,pad>,6>;
void pack(const Six& a,PackedRow& v){
    for(int j=0;j<n/2;j++)for(int i=0;i<6;i++){
        int l=a[i][2*j],h=a[i][2*j+1];assert(l<13&&h<13);
        v[j].x[i]=Word(l+256*h);
    }
}
// floor(20165*x/2^18) = floor(x/13) for each 0 <= x <= 65535.
inline __m256i reduce13(__m256i v){
    auto q=_mm256_mulhi_epu16(_mm256_set1_epi16(20165),v);
    q=_mm256_srli_epi16(q,2);
    return _mm256_sub_epi16(v,_mm256_mullo_epi16(q,_mm256_set1_epi16(13)));
}
void applyTile(const Tile& t,const PackedRow& v,Six& out,int start){
    __m256i a[6],b[6];
    for(int i=0;i<6;i++){
        a[i]=_mm256_loadu_si256((const __m256i*)(out[i].data()+start));
        b[i]=_mm256_loadu_si256((const __m256i*)(out[i].data()+start+16));
    }
    const Byte *src=t.bytes.data();
    for(int top=t.first;top<n;top+=400){
        int end=min(top+400,n)/2;
        for(int j=top/2;j<end;j++,src+=64){
            auto l=_mm256_loadu_si256((const __m256i*)src);
            auto h=_mm256_loadu_si256((const __m256i*)(src+32));
#define DOT(I) {auto x=_mm256_set1_epi16(short(v[j].x[I]));a[I]=_mm256_add_epi16(a[I],_mm256_maddubs_epi16(l,x));b[I]=_mm256_add_epi16(b[I],_mm256_maddubs_epi16(h,x));}
            DOT(5) DOT(4) DOT(3) DOT(2) DOT(1) DOT(0)
#undef DOT
        }
        for(int i=0;i<6;i++){a[i]=reduce13(a[i]);b[i]=reduce13(b[i]);}
    }
    for(int i=0;i<6;i++){
        _mm256_storeu_si256((__m256i*)(out[i].data()+start),a[i]);
        _mm256_storeu_si256((__m256i*)(out[i].data()+start+16),b[i]);
    }
}
using Raw=array<array<Byte,pad>,kmax+1>;
int binom[kmax+1][kmax+1]={};
void fillRaw(const V& v,Raw&r){
    assert(v.unit<0&&v.w<=75&&v.w>=0);
    int off=0;memset(&r,0,sizeof(Raw));
    // Independent translation by binomial coefficients.
    for(int j=0;2*j<=v.w;j++){
        int d=v.w-2*j;
        for(int l=dim[d];l<width(d);l++)assert(!v.val.at(off+l));
        for(int l=0;l<dim[d];l++)assert(v.val.at(off+l)<13);
        for(int i=0;i<=j;i++)if(int a=binom[j][i]){
            for(int l=0;l<dim[d];l++)r[i][l]=Byte((r[i][l]+a*v.val[off+l])%13);
        }
        off+=width(d);
    }
    assert(off==int(v.val.size()));
}
struct Square{
    vector<vector<Word>> A;
    Square():A(n,vector<Word>(2*colpad)){}
    void invert(Tile*op){
        // This inversion is used to find each prospective multiplier.
        // Its output is checked by multiplication with the original matrix.
        for(int i=0;i<n;i++)A[i][colpad+i]=1;
        vector<Byte>v(2*colpad);
        for(int j=0;j<n;j++){
            if(!(j%320))for(auto&row:A)for(auto&x:row)x%=13;
            int i=j;while(i<n&&A[i][j]%13==0)i++;assert(i<n);
            if(i!=j)swap(A[j],A[i]);
            int a=inv[A[j][j]%13];
            for(int t=0;t<2*colpad;t++)A[j][t]=v[t]=Byte((A[j][t]%13)*a%13);
            for(int k=0;k<n;k++)if(k!=j)if(int b=A[k][j]%13)ax(A[k].data(),v.data(),2*colpad,13-b);
        }
        for(int j=0;j<colpad/32;j++)op[j].init(0);
        for(int i=0;i<n;i++){
            for(int j=0;j<colpad;j++)v[j]=Byte(A[i][colpad+j]%13);
            for(int j=0;j<colpad/32;j++)op[j].insert(i,v.data()+32*j);
        }
    }
};
struct Checker {
    vector<Raw> rhs;
    vector<int> cols;
    Tile op[colpad/32];
    Packed mat;
    vector<array<int,ncoeff>> factors;
    void init(){
        for(int i=0;i<=kmax;i++){
            binom[i][0]=1;
            for(int j=1;j<=i;j++)binom[i][j]=(binom[i-1][j]+binom[i-1][j-1])%13;
        }
        for(int j=0;j<=kmax;j++)for(int i=0;i<=j;i++)
            for(int k=0;k<j-i;k++)binom[j][i]=binom[j][i]*6%13;
        Matrix M0(75);assert(M0.basis.size()==M);
        auto f=fopen((dir+"poly.bin").c_str(),"rb");assert(f);
        auto Y=getv<int>(f);cols=getv<int>(f);
        assert(M0.basis==Y&&cols.size()==n);
        // Use the original pivot ordering, unlike the discovery pass.
        ifstream in(dir+"path_6.txt");vector<int>degree;
        for(int i=0;i<n;i++){
            int d,j,z,c;in>>d>>j>>z>>c;
            assert(in&&c==cols[i]&&c>=0&&c<M&&d>=45&&d<=75);
            assert(!i||degree.back()<=d);
            degree.push_back(d);
        }
        for(int i=0;i<pad/32;i++)for(int j=0;j<=kmax;j++){
            int d=wt(Y.at(32*i))+2*j;
            int start=int(lower_bound(degree.begin(),degree.end(),d)-degree.begin());
            mat.data[j][i].init(start);
        }
        Square B;
        for(int i=0;i<n;i++){
            int d=get<int>(f);assert(d==degree[i]);auto x=getrep(f,d);Raw r;
            fillRaw(x,r);
            for(int k=0;k<n;k++)B.A[i][k]=r[0][cols[k]];
            for(int k=0;k<=kmax;k++)for(int j=0;j<pad/32;j++)mat.data[k][j].insert(i,r[k].data()+32*j);
        }
        assert(fgetc(f)==EOF&&fclose(f)==0);
        B.invert(op);
        ifstream goals(dir+"six.txt");rhs.resize(6);
        const int expected[6]={6,7,9,10,11,12};
        for(int j=0;j<6;j++){
            int w,m;goals>>w>>m;
            assert(goals&&w==expected[j]&&m>0);
            V v;v.reset(w);
            for(int l=0;l<m;l++){
                int i,z,d,h,k,a;goals>>i>>z>>d>>h>>k>>a;
                int id=key(i,z,d,h);
                assert(goals&&k>=0&&wt(id)+2*k<=w&&a>0&&a<13);
                int pos=M0.pos.at(id)+size0[w]-size0[w-2*k];
                v.val.at(pos)=Byte((v.val.at(pos)+a)%13);
            }
            for(int i=0;i<16;i++)v=M0.apply(0,v);
            fillRaw(v,rhs[j]);
        }
        f=fopen((dir+"final.coeff").c_str(),"rb");assert(f);factors.resize(12);
        for(auto&v:factors)for(int&x:v){x=fgetc(f);assert(x>=0&&x<13);}
        assert(fgetc(f)==EOF&&fclose(f)==0);
        assert(factors[0][0]!=0);
    }
    void right(int k,Six& a){
        // a initially equals sum_{j>0} X[k-j] M_j. Return W[k] - a.
        for(int i=0;i<6;++i){
            array<int,M> row={};
            for(int j=max(0,k-ncoeff+1);j<=min(k,14);j++){
                int f=i?factors[i+1][k-j]:factors[0][k-j];
                int g=i?factors[i+6][k-j]:0;
                for(int l=0;l<M;l++)row[l]+=f*rhs[i][j][l]-g*rhs[0][j][l];
            }
            for(int l=0;l<M;l++)a[i][l]=Word((row[l]-a[i][l]+13*200)%13);
            for(int l=M;l<pad;l++)assert(!a[i][l]);
        }
    }
    void run(){
        auto t0=Clock::now();
        auto sec=[&](){return chrono::duration<double>(Clock::now()-t0).count();};
        init();cout<<"initialized "<<sec()<<endl;
        vector<PackedRow>buffer(kmax+1);
        for(int k=0;k<=smax;k++){
            Six a={},v={},s={};
            for(int j=1;j<=min(kmax,k);j++){
                auto&x=buffer[(k-j)%(kmax+1)];
                for(int l=0;l<pad/32;l++)applyTile(mat.data[j][l],x,a,32*l);
            }
            right(k,a);
            for(int j=0;j<6;j++)for(int l=0;l<n;l++)v[j][l]=a[j][cols[l]];
            PackedRow y;pack(v,y);
            for(int l=0;l<colpad/32;l++)applyTile(op[l],y,s,32*l);
            auto&x=buffer[k%(kmax+1)];pack(s,x);
            if(k>last)for(auto&row:s)for(auto w:row)assert(w==0);
            Six test={};
            for(int l=0;l<pad/32;l++)applyTile(mat.data[0][l],x,test,32*l);
            assert(a==test);
            if(k%1000==999)cout<<k+1<<" coefficients checked "<<sec()<<endl;
        }
        cout<<"All six polynomial identities verified on "<<M<<" columns through coefficient "<<smax<<" in "<<sec()<<" seconds."<<endl;
    }
};
int main(){Checker C;C.run();return 0;}
