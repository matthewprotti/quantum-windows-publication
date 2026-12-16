// Exhaust the marked, right-moving, six-cancellation configurations over F3.
// Output each solution as companion last column, form upper triangle and K e0.
#include <array>
#include <iostream>
#include <stdexcept>
using namespace std;
struct M{int a[4][4]={}; int *operator[](int i){return a[i];}};
M eye(){M e;for(int i=0;i<4;i++)e[i][i]=1;return e;}
M prod(M X,M Y){
 M R;
 for(int i=0;i<4;i++)for(int j=0;j<4;j++){
  for(int k=0;k<4;k++)R[i][j]+=X[i][k]*Y[k][j];
  R[i][j]%=3;
 }
 return R;
}
M diff(M X,M Y){
 for(int i=0;i<4;i++)for(int j=0;j<4;j++)X[i][j]=(X[i][j]+3-Y[i][j])%3;
 return X;
}
M tr(M X){M Y;for(int i=0;i<4;i++)for(int j=0;j<4;j++)Y[i][j]=X[j][i];return Y;}
bool nz(M X,int start=0,int stop=4){
 for(int i=0;i<4;i++)for(int j=start;j<stop;j++)if(X[i][j])return true;
 return false;
}
bool inv(M X,M &Y){
 Y=eye();
 for(int i=0;i<4;i++){
  int k=i;while(k<4&&!X[k][i])k++;
  if(k==4)return false;
  for(int j=0;j<4;j++){swap(X[i][j],X[k][j]);swap(Y[i][j],Y[k][j]);}
  int r=X[i][i];
  for(int j=0;j<4;j++){X[i][j]=r*X[i][j]%3;Y[i][j]=r*Y[i][j]%3;}
  for(int k=0;k<4;k++)if(k!=i){
    int b=3-X[k][i];
    for(int j=0;j<4;j++){X[k][j]=(X[k][j]+b*X[i][j])%3;Y[k][j]=(Y[k][j]+b*Y[i][j])%3;}
  }
 }
 return true;
}
int main(){
 int frames=0,admissible=0,passed=0,hits=0;
 for(int i=1;i<81;i++)if(i%3){
  M C;
  for(int j=0,t=i;j<4;j++,t/=3){C[j][3]=t%3;if(j<3)C[j+1][j]=1;}
  for(int h=0;h<729;h++){
   M J,U;int t=h;
   for(int a=0;a<4;a++)for(int b=a+1;b<4;b++,t/=3){
    J[a][b]=t%3;J[b][a]=(3-t%3)%3;
   }
   if(!inv(J,U))continue;
   frames++;
   M T=prod(prod(U,tr(C)),J),Q=prod(T,C),IQ,IT,E;
   if(!inv(T,IT)||!inv(Q,IQ))throw runtime_error("singular adjoint");
   if(!inv(diff(Q,eye()),E))continue;
   admissible++;
   M g=prod(J,diff(IQ,eye())),f=prod(J,diff(eye(),Q));
   for(int v=1;v<81;v++){
    M K;
    for(int j=0,t=v;j<4;j++,t/=3)K[j][0]=t%3;
    for(int j=1;j<4;j++)for(int a=0;a<4;a++){
     for(int k=0;k<4;k++)K[a][j]+=IT[a][k]*K[k][j-1];
     K[a][j]%=3;
    }
    if(nz(diff(prod(prod(tr(K),g),K),f)))continue;
    M N=diff(prod(prod(T,K),C),K);
    if(nz(N,0,3))throw runtime_error("cyclic identity");
    if(!nz(N,3,4))continue;
    passed++;
    if(nz(diff(prod(T,K),prod(prod(K,E),T)),0,1))continue;
    hits++;
    cout<<i<<" "<<h<<" "<<v<<"\n";
   }
  }
 }
 cout<<"counts "<<frames<<" "<<admissible<<" "<<passed<<" "<<hits<<"\n";
}
