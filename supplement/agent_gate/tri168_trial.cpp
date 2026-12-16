
#include <windows.h>
#include <iostream>
#include <array>
#include <map>
using namespace std;
using P=array<int,22>;
int main(){
 SetPriorityClass(GetCurrentProcess(),IDLE_PRIORITY_CLASS);
 int cases=0;
 map<P,int> ds;
 for(int i=1;i<371293;++i){
    int z=i;P d{1},h{1};
    for(int j=1;j<6;++j)d[j]=z%13,z/=13;
    for(int j=1;j<=16;++j){
      int s=0;
      if(j<=6){for(int k=0;k<=j;++k)s+=d[k]*d[j-k];}
      else{for(int k=1;k<j;++k)s-=7*h[k]*h[j-k];}
      h[j]=(s%13+13)%13;
      if(j>=7){s=h[j];for(int k=1;k<j;++k)s-=d[k]*d[j-k];d[j]=(s*7%13+13)%13;}
    }
    if(h[11]||h[12]||h[13]||h[14])continue;
    bool sq=!(h[4]||h[5]||h[6]);
    if(sq)continue;
    bool a=!(d[7]||d[8]), b=!((h[16]+d[1]*h[15])%13);
    if(a||b){cout<<"d";for(int j=1;j<=9;++j)cout<<" "<<d[j];cout<<" h";for(int j=1;j<=16;++j)cout<<" "<<h[j];cout<<" a,b "<<a<<b<<endl;}
    ++cases;
 }
 cout<<"cases "<<cases<<endl;
}
