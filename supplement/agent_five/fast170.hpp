#pragma once
// Accumulate at most 192 residue products between reductions. Matrix entries
// are in [0,12]. No 16-bit overflow; VPMADDUBSW sees only positive bytes.
namespace fast {
constexpr int BS=128;
struct Part {const vector<U8>* data;int len;};
inline __m256i normalize(__m256i v){
    auto mult=_mm256_set1_epi16(5041),p=_mm256_set1_epi16(13);
    auto q=_mm256_mulhi_epu16(v,mult);
    auto r=_mm256_sub_epi16(v,_mm256_mullo_epi16(q,p));
    return _mm256_min_epu16(r,_mm256_sub_epi16(r,p));
}
inline __m256i read32(Part p,int start){
    if(start+32<=0||!p.len)return _mm256_setzero_si256();
    auto&v=*p.data;
    if(start>=0&&start+32+(start%2)<=p.len){
        auto q=_mm_loadu_si128((const __m128i*)(v.data()+start/2));
        auto h=_mm_srli_epi16(q,4);
        __m128i t,u;
        if(!(start&1)){t=_mm_unpacklo_epi8(q,h);u=_mm_unpackhi_epi8(q,h);}
        else{
            auto l=_mm_loadu_si128((const __m128i*)(v.data()+1+start/2));
            t=_mm_unpacklo_epi8(h,l);u=_mm_unpackhi_epi8(h,l);
        }
        return _mm256_and_si256(_mm256_inserti128_si256(_mm256_castsi128_si256(t),u,1),_mm256_set1_epi8(15));
    }
    alignas(32) U8 row[32]={};
    for(int j=0;j<32;++j)if(start+j>=0&&start+j<p.len)row[j]=U8(unpack(v,start+j));
    return _mm256_load_si256((const __m256i*)row);
}
inline void update6(U16**ptr,const U16 *mix,const __m256i *b,int r,int sz,int offset){
    __m256i lo[6],hi[6];
    for(int i=0;i<6;i++){
        lo[i]=_mm256_loadu_si256((const __m256i*)(ptr[i]+offset));
        hi[i]=_mm256_loadu_si256((const __m256i*)(ptr[i]+offset+16));
    }
    for(int j=0;j<sz;++j){
        auto b0=b[2*j],b1=b[2*j+1];
#define DOTROW(I) {auto v=_mm256_set1_epi16(short(mix[(j*r)+(I)]));lo[I]=_mm256_add_epi16(lo[I],_mm256_maddubs_epi16(b0,v));hi[I]=_mm256_add_epi16(hi[I],_mm256_maddubs_epi16(b1,v));}
        DOTROW(0) DOTROW(1) DOTROW(2) DOTROW(3) DOTROW(4) DOTROW(5)
#undef DOTROW
    }
    for(int i=0;i<6;i++){
        _mm256_storeu_si256((__m256i*)(ptr[i]+offset),normalize(lo[i]));
        _mm256_storeu_si256((__m256i*)(ptr[i]+offset+16),normalize(hi[i]));
    }
}
template<class Getter>
void update(const vector<U16*>&dst,int l,int n,const vector<Part>&src,Getter cf){
    int R=int(dst.size()),S=int(src.size());
    if(!R||!S||l>=n)return;
    const int KK=160;
    vector<U16> mix(R*(KK/2));
    alignas(32) __m256i B[KK];
    for(int t=0;t<S;t+=KK){
        int r=min(S-t,KK);
        int pairs=(r+1)/2;
        for(int j=0;j<pairs;j++)for(int i=0;i<R;i++){
            int p=cf(i,t+2*j),q=2*j+1<r?cf(i,t+2*j+1):0;
            assert(p>=0&&p<13&&q>=0&&q<13);
            mix[j*R+i]=U16(p+256*q);
        }
        for(int x=l;x<n;x+=32){
            for(int j=0;j<pairs;j++){
                auto s0=src[t+2*j],s1=2*j+1<r?src[t+2*j+1]:Part{nullptr,0};
                auto v=read32(s0,x+s0.len-n),w=read32(s1,x+s1.len-n);
                auto l0=_mm256_unpacklo_epi8(v,w),l1=_mm256_unpackhi_epi8(v,w);
                B[2*j]=_mm256_permute2x128_si256(l0,l1,0x20);
                B[2*j+1]=_mm256_permute2x128_si256(l0,l1,0x31);
            }
            int i=0;
            if(x+32<=n)for(;i+6<=R;i+=6)update6(const_cast<U16**>(dst.data()+i),mix.data()+i,B,R,pairs,x);
            for(;i<R;i++){
                alignas(32) U16 tmp[32]={};
                int len=min(32,n-x);
                copy_n(dst[i]+x,len,tmp);
                auto lo=_mm256_load_si256((const __m256i*)tmp),hi=_mm256_load_si256((const __m256i*)(tmp+16));
                for(int j=0;j<pairs;++j){
                    auto v=_mm256_set1_epi16(short(mix[j*R+i]));
                    lo=_mm256_add_epi16(lo,_mm256_maddubs_epi16(B[2*j],v));
                    hi=_mm256_add_epi16(hi,_mm256_maddubs_epi16(B[2*j+1],v));
                }
                _mm256_store_si256((__m256i*)tmp,normalize(lo));
                _mm256_store_si256((__m256i*)(tmp+16),normalize(hi));
                copy_n(tmp,len,dst[i]+x);
            }
        }
    }
}
inline int gauss(Step&L,const vector<pair<Key,int>>&rows,int begin,vector<Acc>&Y){
    int n=L.n;
    vector<int>active;
    vector<vector<U8>> used(Y.size(),vector<U8>(n));
    for(int i=0;i<int(Y.size());++i){
        for(auto&v:Y[i])v%=13;
        Y[i].steps=0;active.push_back(i);
    }
    constexpr int panel=96;
    for(int t=0;t<n&&!active.empty();t+=panel){
        int end=min(t+panel,n);
        vector<int>next;
        for(int i:active){
            auto&y=Y[i];bool inserted=false;
            for(int j=t;j<end;++j)if(int a=y[j]%13){
                auto&p=L.piv[j];
                if(!p.empty()){
                    used[i][j]=U8(13-a);
                    for(int q=j+1;q<end;++q)y[q]+=U16((13-a)*unpack(p,q-j));
                    continue;
                }
                int inv=inverses[a];
                p.resize(n-j);
                for(int q=j;q<end;q++)p[q-j]=U8(y[q]%13*inv%13);
                for(int k=t;k<j;k++)if(used[i][k])y.addPacked(k,L.piv[k],used[i][k]);
                for(int q=end;q<n;q++)p[q-j]=U8(y[q]%13*inv%13);
                assert(p[0]==1);pack(p);used[i][j]=U8(inv);
                L.hist[j].assign(used[i].begin(),used[i].begin()+j+1);pack(L.hist[j]);
                L.src[j]=rows[begin+i];L.rk++;inserted=true;break;
            }
            if(!inserted)next.push_back(i);
        }
        active.swap(next);
        vector<U16*>ptr;vector<Part>src;vector<int>js;
        for(int i:active)ptr.push_back(Y[i].data());
        for(int j=t;j<end;j++)if(!L.piv[j].empty()){
            src.push_back({&L.piv[j],n-j});js.push_back(j);
        }
        update(ptr,end,n,src,[&](int i,int j){return used[active[i]][js[j]];});
    }
    return int(active.size());
}
inline void solve(const Step&L,vector<Dense>&state){
    int n=L.n,nn=n-L.rk;
    vector<int> piv,units;
    for(int j=n-1;j>=0;j--)if(L.freepos[j]>=0){
        state[j].unit(nn-1-L.freepos[j]);units.push_back(j);
    }else piv.push_back(j);
    for(int t=0;t<int(piv.size());t+=BS){
        int r=min(BS,int(piv.size())-t);
        vector<Acc> y(r,Acc(nn));
        vector<U16*>ptr;vector<Part>src;
        for(int i=0;i<r;i++){
            ptr.push_back(y[i].data());
            int j=piv[t+i];auto&p=L.piv[j];
            for(int k:units){
                if(k<j)break;
                if(int a=unpack(p,k-j))y[i][L.freepos[k]]=U16(13-a);
            }
        }
        for(int j=0;j<t;j++){
            auto&v=state[piv[j]];
            src.push_back({&v.v,v.len});
        }
        update(ptr,0,nn,src,[&](int i,int j){
            int k=piv[t+i];int a=unpack(L.piv[k],piv[j]-k);return a?13-a:0;
        });
        for(int i=0;i<r;i++){
            int k=piv[t+i];auto&p=L.piv[k];
            for(int j=0;j<i;j++)if(int c=unpack(p,piv[t+j]-k))state[piv[t+j]].add(y[i],13-c);
            state[k].extract(y[i]);
        }
    }
}
inline size_t convert(vector<Dense>&rep,const vector<Dense>&state,int safe,int f,int n){
    vector<int>changed,unit,piv;
    vector<Part>src;
    for(int j=n-f;j<n;j++){
        auto&u=state[j];
        if(u.len<0)unit.push_back(j);
        else {piv.push_back(j);src.push_back({&u.v,u.len});}
    }
    for(int j=0;j<int(rep.size());++j){
        auto&v=rep[j];
        if(v.reach()<=safe)continue;
        if(v.len<0)v=state[n+v.len];
        else changed.push_back(j);
    }
    int nw=int(unit.size());
    for(int t=0;t<int(changed.size());t+=2*BS){
        int r=min(2*BS,int(changed.size())-t);
        vector<Acc>y(r,Acc(nw));vector<U16*>ptr;
        for(int i=0;i<r;i++){
            ptr.push_back(y[i].data());
            auto &v=rep[changed[t+i]];
            for(int j:unit)if(j>=n-v.len)y[i][nw+state[j].len]=U16(unpack(v.v,j-n+v.len));
        }
        update(ptr,0,nw,src,[&](int i,int j){
            auto&v=rep[changed[t+i]];
            int q=piv[j]-n+v.len;
            return q>=0?unpack(v.v,q):0;
        });
        for(int i=0;i<r;i++)rep[changed[t+i]].extract(y[i]);
    }
    return changed.size();
}
}

