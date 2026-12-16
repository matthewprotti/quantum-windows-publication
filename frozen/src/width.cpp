// Exact test of the b+1 width bound for all right input rotations of a gate.
// Supply an 8 by 8 backward label matrix on stdin in row-major order.
#include <iostream>
#include <algorithm>
#include <array>
#include <vector>
#include <stdexcept>
using namespace std;
using Row=array<int,4>;
using Poly=array<int,9>;
struct Mat{Row a[4]={};Row& operator[](int i){return a[i];}};
using Gate=array<Mat,4>;
void check(bool b){if(!b)throw runtime_error("width disagreement");}
int form(Row a,Row b){
 return (9+a[0]*b[1]-a[1]*b[0]+a[2]*b[3]-a[3]*b[2])%3;
}
Mat prod(Mat A,Mat B){
 Mat C;
 for(int i=0;i<4;i++)for(int j=0;j<4;j++){
  for(int k=0;k<4;k++)C[i][j]+=A[i][k]*B[k][j];
  C[i][j]%=3;
 }
 return C;
}
Mat inv(Mat X){
 Mat Y;
 for(int i=0;i<4;i++){
  Y[i][i]=1;
 }
 for(int i=0;i<4;i++){
  int j=i;while(j<4&&!X[j][i])j++;
  check(j<4);swap(Y[j],Y[i]);swap(X[j],X[i]);
  int t=X[i][i];
  for(int l=0;l<4;l++){X[i][l]=X[i][l]*t%3;Y[i][l]=Y[i][l]*t%3;}
  for(int k=0;k<4;k++)if(k!=i){
   int r=3-X[k][i];
   for(int l=0;l<4;l++){X[k][l]=(X[k][l]+r*X[i][l])%3;Y[k][l]=(Y[k][l]+r*Y[i][l])%3;}
  }
 }
 return Y;
}
int deg(Poly a){for(int k=8;k>=0;k--)if(a[k])return k;return -1;}
Poly gcdp(Poly a,Poly b){
 int n;
 while((n=deg(b))>=0){
  for(int k=8;k>=n;k--)if(a[k]){
   int z=3-a[k]*b[n]%3;
   for(int j=0;j<=n;j++)a[j+k-n]=(a[j+k-n]+z*b[j])%3;
  }
  swap(a,b);
 }
 return a;
}
Poly pencil(Gate R){
 auto [A,B,C,D]=R;
 Mat K=prod(prod(inv(A),B),A),L=prod(C,K),H=prod(D,A);
 // det(x^2 I - x K + z(L-H) - z x C), collect powers of z.
 array<Poly,5> sum={};Row p={0,1,2,3};
 do{
  int sign=1;
  for(int i=0;i<4;i++)for(int j=0;j<i;j++)if(p[j]>p[i])sign=-sign;
  array<Poly,5> f={};f[0][0]=sign;
  for(int i=0;i<4;i++){
   int j=p[i];array<Poly,5> g={};
   for(int z=0;z<=i;z++)for(int k=0;k<=2*i-z;k++)if(f[z][k]){
    int v=f[z][k];if(i==j)g[z][k+2]+=v;
    g[z][k+1]-=v*K[i][j];g[z+1][k]+=v*(L[i][j]-H[i][j]);g[z+1][k+1]-=v*C[i][j];
   }
   f=g;
  }
  for(int z=0;z<=4;z++)for(int k=0;k<=8;k++)sum[z][k]+=f[z][k];
 }while(next_permutation(p.begin(),p.end()));
 Poly common={};
 for(Poly r:sum){
  for(auto &a:r)a=(a%3+3)%3;
  common=gcdp(common,r);
 }
 check(deg(common)>=0&&common[0]!=0);
 return common;
}
// Work backwards from the forbidden escaping components. Each is a row vector
// on the current window. Stop at the first invariant constraint space.
template<int L> int stable(Gate R){
 constexpr int n=4*L;
 using V=array<int,n>;
 V basis[n]={};int count=0;
 auto insert=[&](V v){
  for(int k=0;k<n;k++)if(v[k]){
   if(!basis[k][k]){
    int q=v[k];for(int j=k;j<n;j++)basis[k][j]=v[j]*q%3;
    count++;return;
   }
   int q=3-v[k];for(int j=k;j<n;j++)v[j]=(v[j]+q*basis[k][j])%3;
  }
 };
 for(int i=0;i<4;i++){
  V r={};for(int j=0;j<8;j++)r[n-8+j]=R[2+j/4][i][j%4];insert(r);
 }
 while(count<n){
  int old=count;
  for(int k=0;k<n;k++)if(basis[k][k]){
   V w={};
   for(int u=0;u<n;u++)if(basis[k][u]){
    int a=u/4;
    for(int b=a/2*2;b<a/2*2+2;b++)if(b>0){
     Row f=R[2*(a%2)+b%2][u%4];
     for(int j=0;j<4;j++)w[4*(b-1)+j]+=basis[k][u]*f[j];
    }
   }
   for(int &x:w)x%=3;
   insert(w);
  }
  if(count==old)break;
 }
 return n-count;
}
int main(){
 Gate base;
 for(int i=0;i<8;i++)for(int j=0;j<8;j++){
  int k;check(bool(cin>>k)&&0<=k&&k<3);base[2*(i/4)+j/4][i%4][j%4]=k;
 }
 vector<Row> rows;
 for(int i=1;i<81;i++){
  Row v;int t=i;for(auto &x:v){x=t%3;t/=3;}rows.push_back(v);
 }
 int n=0,stats[2][3]={},nonlinear=0;
 for(Row a:rows)for(Row b:rows)if(form(a,b)==1){
  vector<Row> H;for(Row c:rows)if(!form(a,c)&&!form(b,c))H.push_back(c);
  for(Row c:H)for(Row d:H)if(form(c,d)==1){
   Mat G{{a,b,c,d}};
   Gate R={base[0],prod(base[1],G),base[2],prod(base[3],G)};
   for(int r=0;r<2;r++){
    Poly f=pencil(R);
    int h=stable<3>(R),w=stable<5>(R);
    check((deg(f)>0)==(w>0)&&w>=h);
    stats[r][h>0?1:w>0?2:0]++;
    if(w){
     int y=0,z=0;for(int j=0;j<9;j++){y+=f[j];z+=(j%2?2:1)*f[j];}
     if(y%3&&z%3)nonlinear++;
    }
    reverse(R.begin(),R.end());
   }
   n++;
  }
 }
 check(n==51840);
 cout<<n<<" right-leg rotations. Neither / triple / five only per direction\n";
 for(auto r:stats)cout<<r[0]<<" "<<r[1]<<" "<<r[2]<<"\n";
 cout<<"Active directions without a base-field one-layer eigenvalue: "<<nonlinear<<"\n";
}
