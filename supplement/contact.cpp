// Numerical exploration only. In the basis e_(2j)=u^j, e_(2j+1)=x u^j,
// u=x*x-1, e_i e_j=e_(i+j) plus e_(i+j-2) when both indices are odd.
#include <array>
#include <cmath>
#include <complex>
using namespace std;
using Z=complex<double>;
using Poly=array<Z,33>;
Z sq(const Poly&s,int k,int n) {
    Z v{};
    for(int j=max(0,k-n);j<=min(k,n);++j)v+=s[j]*s[k-j];
    if(k%2==0)
        for(int j=max(0,k+2-n);j<=min(k+2,n);++j)if(j%2==1)v+=s[j]*s[k+2-j];
    return v;
}
Poly rootpart(const Poly&h,int n) {
    Poly s{};s[n]=1;
    for(int i=n-1;i>=0;--i) s[i]=(h[n+i]-sq(s,n+i,n))*0.5;
    return s;
}
void proj(const Poly&h,const Poly&B,Z c,Z* r) {
    r[0]=h[6]-h[8]*B[6];
    r[1]=h[5]-h[8]*B[5];
    r[2]=h[3]-c*h[4]-h[8]*(B[3]-c*B[4]);
}
void eval(const Z* y,Z* out) {
    Poly p{},J{},G{},E{},L{},L2{};
    p[32]=1;
    for(int i=0;i<3;i++) {p[30-2*i]=y[i];p[31-2*i]=y[i+3];}
    p[25]=y[6];for(int i=11;i>=0;--i)p[2*i+1]=p[2*i+3]*(-2.*(i+1)/(2*i+1));
    p[25]+=y[7];p[24]=-y[7];
    Poly S=rootpart(p,16), B=rootpart(S,8);
    Z c=B[7]*0.5,w=y[8];
    for(int j=0;j<16;j++) G[j]=sq(S,j,16)-p[j];
    for(int j=0;j<8;j++) J[j]=sq(B,j,8)-S[j];
    E=G;
    for(int i=4;i>=1;--i) {
        L[i]=E[i+8];
        for(int j=0;j<=8;j++){
            E[i+j]-=B[j]*L[i];
            if(i%2 && j%2)E[i+j-2]-=B[j]*L[i];
        }
    }
    for(int j=0;j<=8;j++)L2[j]=sq(L,j,4);
    out[0]=J[7];out[1]=G[15];out[2]=G[14];out[3]=G[13];
    out[4]=L[3]-c*L[4];out[5]=E[7]-E[8]*B[7];
    Z j[3],e[3],l[3];proj(J,B,c,j);proj(E,B,c,e);proj(L2,B,c,l);
    for(int i=0;i<3;i++)out[6+i]=j[i]*w-e[i]+l[i]/(4.*w);
    // For the fourth gate in the u basis, the x^2=u+1 correction
    // contributes c^2 to degree 4 and 2*c*z to degree 2.
    Z Y0=J[6],Y1=B[6]-c*c,Z0=J[5]-c*Y0,Z1=B[5]-c*Y1;
    out[9]=2.*Y0*Z0-c*Y0*Y0;
    out[10]=2.*(Y0*Z1+Y1*Z0)-2.*c*Y0*Y1-4.*(J[3]-c*J[4]+c*c*Z0);
    out[11]=2.*Y1*Z1-c*Y1*Y1-4.*(B[3]-c*B[4]+c*c*Z1+c*c*c);
}
extern "C" __declspec(dllexport) void run(const double* x,double* f,double* h) {
    Z a[9],y[12];
    for(int j=0;j<9;j++)a[j]=x[j];
    eval(a,y);
    for(int j=0;j<12;j++)f[j]=y[j].real();
    for(int j=0;j<9;j++){
        a[j].imag(1e-25);
        eval(a,y);
        for(int i=0;i<12;i++)h[i*9+j]=y[i].imag()/1e-25;
        a[j].imag(0.);
    }
}
