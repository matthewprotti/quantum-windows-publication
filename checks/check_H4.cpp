// Regenerate marked cyclic coordinates in dimension four over F3 directly
// from algebra. Compiles with clang++ -std=c++17 -O2. No project dependencies.
#include <array>
#include <map>
#include <utility>
#include <iostream>
#include <cassert>
using namespace std;
typedef array<int,4> V;
typedef array<V,4> M;
M I = {{{1,0,0,0},{0,1,0,0},{0,0,1,0},{0,0,0,1}}};
M zero={};
M tr(M a) {for(int j=0;j<4;j++)for(int k=0;k<j;k++)swap(a[j][k],a[k][j]);return a;}
M operator*(M a, M b){
 M r={};for(int j=0;j<4;j++)for(int k=0;k<4;k++){
  for(int u=0;u<4;u++) r[j][k]+=a[j][u]*b[u][k];
  r[j][k]%=3;
 }return r;
}
V operator*(M a, V b){
 V r={};for(int j=0;j<4;j++){for(int u=0;u<4;u++)r[j]+=a[j][u]*b[u]; r[j]%=3;}return r;
}
M operator-(M a,M b){
 for(int j=0;j<4;j++)for(int k=0;k<4;k++)a[j][k]=(a[j][k]-b[j][k]+3)%3;
 return a;
}
M inverse(M a) {
 M r=I;
 for(int j=0;j<4;j++){
  int p=j;while(p<4&&!a[p][j])p++;
  if(p==4)return zero;
  swap(a[p],a[j]);swap(r[p],r[j]);
  int z=a[j][j];for(int k=0;k<4;k++){a[j][k]=a[j][k]*z%3;r[j][k]=r[j][k]*z%3;}
  for(int i=0;i<4;i++)if(i!=j){
   int t=3-a[i][j];
   for(int k=0;k<4;k++){a[i][k]=(a[i][k]+t*a[j][k])%3; r[i][k]=(r[i][k]+t*r[j][k])%3;}
  }
 }
 assert(a==I);return r;
}
V digits(int n) {V x;for(int &e:x){e=n%3;n/=3;} return x;}
int main(){
 int pairs=0,eligible=0,tails=0,records=0;
 map<pair<int,int>,int> freq;
 for(int n=1;n<81;n++){
  M Ct={I[1],I[2],I[3],digits(n)};
  if(!Ct[3][0])continue;
  M C=tr(Ct);
  for(int fr=0;fr<729;fr++){
   M J={};int f=fr;
   for(int j=0;j<4;j++)for(int k=0;k<j;k++){J[j][k]=f%3;J[k][j]=2*f%3;f/=3;}
   M Ji=inverse(J);if(Ji==zero)continue;
   ++pairs;M T=Ji*Ct*J,Q=T*C,G=inverse(Q-I);
   if(G==zero)continue;
   ++eligible;M Ti=inverse(T),W=J*(inverse(Q)-I),B=J*(I-Q);
   for(int k=1;k<81;k++){
    M Kt={};Kt[0]=digits(k);
    for(int j=0;j<3;j++)Kt[j+1]=Ti*Kt[j];
    M K=tr(Kt);
    if(Kt*W*K!=B)continue;
    M N=T*K*C-K;
    assert(tr(N)[0]==V{} && tr(N)[1]==V{} && tr(N)[2]==V{});
    if(N==zero)continue;
    ++tails;
    if(T*Kt[0]!=K*(G*(T*I[0])))continue;
    ++records;int hit=0;
    for(int a=0;a<3;a++)for(int b=0;b<3;b++){
     M P=Q*Q;for(int i=0;i<a;i++)P=P-(zero-Q);for(int i=0;i<b;i++)P=P-(zero-I);
     if(P==zero){++freq[{a,b}];++hit;}
    }
    assert(hit==1);
   }
  }
 }
 cout<<pairs<<" pairs, "<<eligible<<" eligible, "<<tails<<" finite tails, "<<records<<" marked records\n";
 for(auto x:freq)cout<<"Q^2 + "<<x.first.first<<"Q + "<<x.first.second<<"I : "<<x.second<<"\n";
}
