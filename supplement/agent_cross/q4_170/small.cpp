// Additional specialized relations in the open set when T itself is in F13.
#define Q_ONLY
#include "trial.cpp"
vector<Byte> reduce1(Rref& P,const vector<Byte>&v){
    vector<Word>a(v.begin(),v.end());int ct=0;
    for(int j=N-1;j>=0;--j)if(!P.p[j].empty())if(int c=a[j]%13){
        if(++ct==400){for(int i=0;i<=j;i++)a[i]%=13;ct=1;}
        ax(a.data(),P.p[j].data(),int(P.p[j].size()),13-c);
    }
    vector<Byte>b(N);
    for(int j=0;j<N;j++)b[j]=Byte(a[j]%13);
    return b;
}
vector<Byte> sequence_target(Evalmat&A,int q,bool g2){
    ifstream in(dir+"six.txt");assert(in);
    for(int j=0;j<6;j++){
        int w,m;in>>w>>m;
        assert(in&&m>0);
        vector<Byte> v(N);
        for(int l=0;l<m;l++){
            int i,z,d,h,t,x;in>>i>>z>>d>>h>>t>>x;assert(in&&x>0&&x<13);
            for(int a=0;a<t;a++)x=x*q%13;
            int k=A.pos.at(key(i,z,d,h));
            v[k]=Byte((v[k]+x)%13);
        }
        if((j==0&&!g2)||(j==5&&g2))return v;
    }
    assert(false);return {};
}
void rec(Evalmat&A,Rref&P,int q,bool g2){
    int m=A.D-(g2?12:6);
    auto v=sequence_target(A,q,g2);
    vector<vector<Byte>> mat(N);
    for(int i=0;i<=m;i++){
        auto r=reduce1(P,v);
        r.resize(N+m+1);r[N+i]=1;
        bool done=true;
        for(int k=0;k<N;k++)if(r[k]){
            if(mat[k].empty()){
                int a=inv[r[k]];for(auto&x:r)x=Byte(a*x%13);
                mat[k]=move(r);done=false;break;
            }
            int a=13-r[k];for(int j=k;j<=N+m;j++)r[j]=Byte((r[j]+a*mat[k][j])%13);
        }
        if(done){
            cout<<"gpower "<<(g2?2:1)<<" deg "<<i<<" coeff";
            for(int j=0;j<=i;j++)cout<<" "<<int(r[N+j]);
            cout<<endl;return;
        }
        if(i<m)v=A.ops[0].apply(v);
    }
    cout<<"no relation for gpower "<<(g2?2:1)<<endl;
}
int main(int argc,char**argv){
    assert(argc==3);int q=stoi(argv[1]);int D=stoi(argv[2]);
    assert(q>=0&&q<13&&D>=75&&D<=105);
    Evalmat A(q,D);Rref P;
    vector<vector<Byte>>rows;vector<int> idx[MAX];
    for(int d=45;d<=D;d++){
        auto accept=[&](vector<Byte>&v){
            if(P.add(v)){idx[d].push_back(int(rows.size()));rows.push_back(move(v));}
        };
        for(auto&v:A.rows[d])accept(v);
        for(int j=0;j<3;j++)for(int i:idx[d-(j==0?1:j==1?4:5)]){
            auto v=A.ops[j].apply(rows[i]);accept(v);
        }
    }
    cout<<"T "<<q<<" D "<<D<<" rank "<<P.rank<<" dim "<<dim[D]<<endl;
    rec(A,P,q,false);rec(A,P,q,true);
    return 0;
}
