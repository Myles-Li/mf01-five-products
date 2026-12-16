#define ONLY_MATRIX
#include "poly169.cpp"
using Row=vector<Byte>;
struct Probe {
    Matrix&A;
    int N,T;
    vector<Row> op[3],piv,rows;
    vector<int>cols;
    vector<int> layer[MAX];
    const int shift[3]={7,4,5};
    Probe(Matrix& a,int t):A(a),N(int(a.basis.size())),T(t),piv(N){
        for(int j=0;j<3;j++)for(auto&v:A.ops[j])op[j].push_back(eval(v));
    }
    Row eval(const V&v){
        Row r(N);
        if(v.unit>=0)r[v.unit]=1;
        else{
            int c=1,p=0;
            for(int d=v.w;d>=0;d-=2){
                for(int k=0;k<dim[d];k++)r[k]=Byte((r[k]+c*v.val[p+k])%13);
                c=c*T%13;p+=width(d);
            }
        }
        return r;
    }
    Row mul(int j,const Row&r){
        vector<int>x(N);
        for(int k=0;k<N;k++)if(int a=r[k]){
            auto&v=op[j].at(k);
            for(int i=0;i<N;i++)x[i]+=a*v[i];
        }
        Row y(N);
        for(int i=0;i<N;i++)y[i]=Byte(x[i]%13);
        return y;
    }
    int reduce(const Row&r,bool keep){
        vector<int>x(r.begin(),r.end());
        for(int i=N-1;i>=0;i--)if(int a=x[i]%13){
            if(piv[i].empty()){
                if(keep){
                    Row p(i+1);
                    for(int t=0;t<=i;t++)p[t]=Byte(x[t]*inv[a]%13);
                    piv[i]=move(p);cols.push_back(i);
                }
                return i;
            }
            for(int t=0;t<i;t++)x[t]+=(13-a)*piv[i][t];
        }
        return -1;
    }
    void test(string path){
        ofstream out(path);
        for(int d=0;d<=A.D;d++){
            int begin=int(rows.size());
            auto trial=[&](int j,int i,Row r){
                int col=reduce(r,true);
                if(col<0)return;
                layer[d].push_back(int(rows.size()));
                rows.push_back(move(r));
                out<<d<<" "<<j<<" "<<i<<" "<<col<<"\n";
            };
            for(int i=0;i<A.raw.size();i++)if(A.raw[i].w==d)trial(-1,i,eval(A.raw[i]));
            for(int j:{1,2,0})if(d>=shift[j])for(int i:layer[d-shift[j]])trial(j,i,mul(j,rows[i]));
            if(d>=60&&(d%5==0||d==A.D)){
                int j=0;
                Row y(N);y[0]=1;
                for(;7*j<=d;j++){
                    if(reduce(y,false)<0)break;
                    if(7*(j+1)<=d)y=mul(0,y);
                }
                cout<<d<<" dim "<<dim[d]<<" rank "<<rows.size()<<" increase "<<int(rows.size())-begin<<" corank "<<dim[d]-int(rows.size())<<" v-power "<<(7*j<=d?j:-1)<<endl;
            }
        }
        ifstream in(dir+"targets169.txt");
        for(int i=0;i<6;i++){
            int w,c;in>>w>>c;
            Row y(N);
            while(c--){
                int j,v,d,h,k,x;in>>j>>v>>d>>h>>k>>x;assert(in);
                while(k--)x=x*T%13;
                int l=A.pos.at(key(j,v,d,h));
                y[l]=Byte((y[l]+x)%13);
            }
            for(int f=0;f<16;f++)y=mul(0,y);
            cout<<"v16 target "<<i<<" remainder col "<<reduce(y,false)<<endl;
        }
    }
};
int main(int argc,char**argv){
    assert(argc==3);
    int D=stoi(argv[1]),T=stoi(argv[2]);
    assert(D>=82&&D<=170&&T>=0&&T<13);
    Matrix A(D);
    Probe P(A,T);
    P.test(dir+"path169_"+to_string(D)+"_"+to_string(T)+".txt");
    return 0;
}
