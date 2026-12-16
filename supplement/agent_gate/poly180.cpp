// Exact polynomial matrix for the shifted projective parameter.
// The .bin files are local scratch. The path contains no field coefficients.
#define main present_entry
#include "present180.cpp"
#undef main
template<class T>T get(FILE*f){T x;assert(fread(&x,sizeof(T),1,f)==1);return x;}
template<class T>vector<T>getv(FILE*f){
    int n=get<int>(f);assert(n>=0&&n<10000000);vector<T>v(n);
    if(n)assert(fread(v.data(),sizeof(T),n,f)==n);return v;
}
V getrep(FILE*f,int w){
    V t;t.w=w;t.unit=get<int>(f);t.val=getv<Byte>(f);return t;
}
struct Matrix{
    int D,top;
    vector<int> basis;
    vector<V> raw,ops[2];
    unordered_map<int,int> pos;
    V apply(int j,const V&r){
        int w=r.w+(j?4:1);
        Acc o(w);
        if(r.unit>=0)o.add(ops[j].at(r.unit),0,1);
        else{
            assert(int(r.val.size())==size0[r.w]);
            int p=0;
            for(int l=0;2*l<=r.w;l++){
                int d=r.w-2*l;
                for(int i=0;i<dim[d];i++)if(int a=r.val[p+i])o.add(ops[j].at(i),l,a);
                for(int i=dim[d];i<width(d);i++)assert(!r.val[p+i]);
                p+=width(d);
            }
        }
        V out;o.write(out);return out;
    }
    Matrix(int up):D(up){
        auto f=fopen((dir+"relations.bin").c_str(),"rb");assert(f);
        top=get<int>(f);
        for(;;){int d=get<int>(f);if(d<0)break;raw.push_back(getrep(f,d));}
        basis=getv<int>(f);
        for(int d=0;d<=D;++d){
            if(d>top){
                for(int i=dim[d-5];i<dim[d-4];++i)basis.push_back(basis[i]+2048);
            }
            for(int m:basis)if(wt(m)<=d)dim[d]++;
            size0[d]=width(d)+(d<2?0:size0[d-2]);
        }
        for(int i=0;i<dim[D];i++)assert(pos.emplace(basis[i],i).second);
        int X[3]={16,2048,65536};
        for(int j=0;j<3;++j){
            int w=wt(X[j]);if(j<2)ops[j].resize(dim[D-w]);
            for(int i=0;i<dim[top-w];i++){
                int d=get<int>(f);assert(d==w+wt(basis[i]));
                auto v=getrep(f,d);if(j<2)ops[j][i]=move(v);
            }
        }
        for(int i=0;i<9;++i){
            int d=get<int>(f);auto v=getrep(f,d);assert(v.unit==pos.at(i));
        }
        assert(fgetc(f)==EOF);fclose(f);
        // Extend the tail by retaining formal multiples by d.
        for(int i=dim[top-4];i<dim[D-4];++i){
            ops[1][i].unit=pos.at(basis[i]+2048);
            ops[1][i].w=wt(basis[i])+4;
        }
        for(int i=dim[top-1];i<dim[D-1];++i){
            int k=pos.at(basis[i]-2048);
            ops[0][i]=apply(1,ops[0][k]);
            assert(ops[0][i].w==wt(basis[i])+1);
        }
    }
};
#ifndef ONLY_MATRIX
int main(){
    auto start=Clock::now();Matrix M(75);
    ifstream in(dir+"path_1.txt");
    int d,j,i,c;
    vector<V> v;vector<int> cols;
    while(in>>d>>j>>i>>c){
        if(j<0)v.push_back(M.raw.at(i));
        else {assert(j<=1);v.push_back(M.apply(j,v.at(i)));}
        assert(v.back().w==d);
        cols.push_back(c);
        if(v.size()%200==0)cout<<"rows "<<v.size()<<" time "<<chrono::duration<double>(Clock::now()-start).count()<<endl;
    }
    assert(v.size()==1946);
    auto out=fopen((dir+"poly.bin").c_str(),"wb");assert(out);
    put(out,M.basis);put(out,cols);
    size_t total=0;
    for(auto&r:v){
        put(out,r);
        for(auto x:r.val)if(x)total++;
    }
    assert(fclose(out)==0);
    cout<<"matrix "<<v.size()<<" x "<<M.basis.size()<<" terms "<<total<<" seconds "<<chrono::duration<double>(Clock::now()-start).count()<<endl;
    return 0;
}

#endif
