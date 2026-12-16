#define main present_entry
#include "present180.cpp"
#undef main
template<class T> T get(FILE*f){T x;assert(fread(&x,sizeof(T),1,f)==1);return x;}
template<class T>vector<T>getv(FILE*f){
    int n=get<int>(f);assert(n>=0&&n<10000000);vector<T>v(n);
    if(n)assert(fread(v.data(),sizeof(T),n,f)==n);return v;
}
V getrep(FILE*f,int w){
    V t;t.w=w;t.unit=get<int>(f);t.val=getv<Byte>(f);return t;
}
struct Sparse {
    int unit=-1;
    vector<Byte>v;
};
int N;
Sparse eval(const V&x,int q){
    Sparse p;p.unit=x.unit;if(x.unit>=0)return p;
    assert(x.val.size()==size0[x.w]);
    p.v.resize(N);
    int s=0,c=1;
    for(int d=x.w;d>=0;d-=2){
        if(!c)break;
        for(int j=0;j<dim[d];j++)p.v[j]=Byte((p.v[j]+c*x.val[s+j])%13);
        c=c*q%13;s+=width(d);
    }
    return p;
}
using Mat=vector<Sparse>;
struct Oper {
    Mat B;
    vector<Byte> apply(const vector<Byte>&x)const{
        assert(int(x.size())==N);
        vector<Word>a(N);int ct=0;
        for(int i=0;i<N;i++)if(x[i]){
            if(++ct>=440){for(auto&y:a)y%=13;ct=1;}
            auto &v=B.at(i);if(v.unit>=0)a[v.unit]+=x[i];
            else{assert(v.v.size()==N);ax(a.data(),v.v.data(),N,x[i]);}
        }
        vector<Byte> y(N);for(int i=0;i<N;i++)y[i]=Byte(a[i]%13);return y;
    }
    vector<Byte> apply(int i)const{
        auto &v=B.at(i);if(v.unit<0){assert(v.v.size()==N);return v.v;}
        vector<Byte>a(N);a[v.unit]=1;return a;
    }
};
struct Evalmat {
    Oper ops[3];
    int top,D;
    vector<int> basis;
    unordered_map<int,int> pos;
    vector<vector<Byte>> rows[MAX];
    vector<int> rowidx[MAX];
    Evalmat(int q,int up):D(up){
        auto f=fopen((dir+"relations.bin").c_str(),"rb");assert(f);
        top=get<int>(f);vector<V> data;
        for(;;){int d=get<int>(f);if(d<0)break;data.push_back(getrep(f,d));}
        basis=getv<int>(f);
        for(int d=0;d<=D;++d){
            if(d>top){
                for(int i=dim[d-5];i<dim[d-4];++i)basis.push_back(basis[i]+2048);
            }
            for(int m:basis)if(wt(m)<=d)dim[d]++;
            size0[d]=width(d)+(d<2?0:size0[d-2]);
        }
        for(int i=0;i<dim[D];i++)assert(pos.emplace(basis[i],i).second);
        N=width(D);
        int X[3]={16,2048,65536};
        for(int j=0;j<3;++j){
            int w=wt(X[j]);
            auto&B=ops[j].B;B.resize(N);
            for(int i=0;i<dim[top-w];i++){
                int d=get<int>(f);assert(d==w+wt(basis[i]));
                B[i]=eval(getrep(f,d),q);
            }
        }
        for(int i=0;i<9;++i){
            int d=get<int>(f);auto v=getrep(f,d);assert(v.unit==pos.at(i));
        }
        assert(fgetc(f)==EOF);fclose(f);
        // New d-multiples beyond the truncation are always kept explicitly.
        for(int i=dim[top-4];i<dim[D-4];++i)ops[1].B[i].unit=pos.at(basis[i]+2048);
        for(int j:{0,2}){
            auto&B=ops[j].B;int w=wt(X[j]);
            for(int i=dim[top-w];i<dim[D-w];++i){
                int k=pos.at(basis[i]-2048);
                if(B[k].unit>=0&&ops[1].B[B[k].unit].unit>=0)
                    B[i].unit=ops[1].B[B[k].unit].unit;
                else B[i].v=ops[1].apply(ops[j].apply(k));
            }
        }
        for(int i=0;i<int(data.size());++i){
            auto&r=data[i];auto z=eval(r,q);
            assert(z.unit<0);
            rows[r.w].push_back(move(z.v));rowidx[r.w].push_back(i);
        }
    }
};
struct Rref {
    int rank=0,det=1;vector<int> cols;
    vector<vector<Byte>>p;
    Rref():p(N){}
    bool add(const vector<Byte>&v){
        vector<Word>a(v.begin(),v.end());int ct=0;
        for(int j=int(v.size())-1;j>=0;j--)if(int b=a[j]%13){
            if(p[j].empty()){
                p[j].resize((j+16)&~15);
                for(int i=0;i<=j;++i)p[j][i]=Byte((a[i]%13)*inv[b]%13);
                rank++;det=det*b%13;cols.push_back(j);return true;
            }
            if(++ct>=440){for(int i=0;i<=j;++i)a[i]%=13;ct=1;}
            ax(a.data(),p[j].data(),int(p[j].size()),13-b);
        }
        return false;
    }
};
#ifndef Q_ONLY
int main(int argc,char**argv){
    assert(argc==4);int q=stoi(argv[1]),D=stoi(argv[2]),mode=stoi(argv[3]);assert(D>=54&&D<110);
    auto t0=Clock::now();
    Evalmat A(q,D);Rref P;
    vector<vector<Byte>> rows;
    int roww=0;vector<int> idx[MAX];
    auto fout=fopen((dir+"path_"+to_string(q)+".txt").c_str(),"w");assert(fout);
    for(int d=45;d<=D;++d){
        auto accept=[&](vector<Byte>&v,int j,int i){
            if(P.add(v)){
                for(int k=dim[d];k<N;k++)assert(!v[k]);
                fprintf(fout,"%d %d %d %d\n",d,j,i,P.cols.back());roww+=d;
                idx[d].push_back(int(rows.size()));rows.push_back(move(v));
            }
        };
        for(int i=0;i<int(A.rows[d].size());i++)accept(A.rows[d][i],-1,A.rowidx[d][i]);
        for(int j=0;j<3;++j)if(mode&(1<<j)){
            int w=j==0?1:j==1?4:5;
            for(int i:idx[d-w]){
                auto v=A.ops[j].apply(rows[i]);accept(v,j,i);
            }
        }
        cout<<"d "<<d<<" added "<<idx[d].size()<<" rank "<<P.rank<<" dim "<<dim[d]<<" res "<<dim[d]-P.rank<<" time "<<chrono::duration<double>(Clock::now()-t0).count()<<endl;
    }
    assert(fclose(fout)==0);
    int colw=0;for(int j:P.cols)colw+=wt(A.basis[j]);
    cout<<"minor "<<P.rank<<" det "<<P.det<<" rows "<<roww<<" columns "<<colw<<" degree bound "<<(roww-colw)/2<<endl;
    return 0;
}

#endif

