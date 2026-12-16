// C++17, integer tables only. Left-edge tests. The right edge is covered
// by reflecting every ordered gate (a permutation of the same domain).
#include <array>
#include <vector>
#include <stdexcept>
#include <iostream>
using namespace std;
int n,q,plusv[20][20],timesv[20][20],negv[20],iv[20];
inline void ck(bool t){if(!t)throw runtime_error("census disagreement");}
inline int a(int x,int y){return plusv[x][y];}
inline int m(int x,int y){return timesv[x][y];}
inline int d(int x,int y){return a(x,negv[y]);}
struct Mat{int w,x,y,z;};
inline Mat mul(Mat A,Mat B){
 return {a(m(A.w,B.w),m(A.x,B.y)),a(m(A.w,B.x),m(A.x,B.z)),a(m(A.y,B.w),m(A.z,B.y)),a(m(A.y,B.x),m(A.z,B.z))};
}
inline Mat scale(int k,Mat X){return {m(k,X.w),m(k,X.x),m(k,X.y),m(k,X.z)};}
inline Mat sum(Mat A,Mat B){return {a(A.w,B.w),a(A.x,B.x),a(A.y,B.y),a(A.z,B.z)};}
inline int det(Mat A){return d(m(A.w,A.z),m(A.x,A.y));}
inline int tr(Mat A){return a(A.w,A.z);}
inline Mat inv(Mat A){int k=iv[det(A)];ck(k!=0);return scale(k,{A.z,negv[A.x],negv[A.y],A.w});}
inline int by_dynamics(Mat A,Mat B,Mat C,Mat D){
 // Film the advancing front. z = -D^{-1} C y on the last two slots.
 // The third boundary zero requires M x = 0; then require M B x = 0.
 Mat H=mul(inv(D),C);
 Mat M=sum(mul(sum(A,scale(negv[1],mul(B,H))),D),mul(mul(H,D),B));
 if(det(M))return 0;
 if(!(M.w||M.x||M.y||M.z))return 2;
 int u=M.w,v=M.x;
 if(!u&&!v){u=M.y;v=M.z;}
 // Test whether B preserves the kernel of the nonzero row (u,v).
 int t=d(m(B.w,v),m(B.x,u)),s=d(m(B.y,v),m(B.z,u));
 return (a(m(u,t),m(v,s))==0);
}
void run(int size){
 q=size;n=(q==9?3:q);
 // The extension field is F3[i] with i^2=-1, encoding a+i*b as a+3*b.
 for(int x=0;x<q;x++){
  iv[x]=0;
  for(int y=0;y<q;y++){
   int u=x%n,b=x/n,v=y%n,c=y/n;
   plusv[x][y]=(u+v)%n+n*((b+c)%n);
   timesv[x][y]=(u*v+n*n-b*c)%n+n*((u*c+v*b)%n);
   if(!a(x,y))negv[x]=y;
   if(m(x,y)==1)iv[x]=y;
  }
  ck(!x||iv[x]!=0);
 }
 vector<Mat> bucket[20];
 for(int u=0;u<q;u++)for(int v=0;v<q;v++)for(int w=0;w<q;w++)for(int z=0;z<q;z++){
   Mat X={u,v,w,z};bucket[det(X)].push_back(X);
 }
 bool raw=q<=7;
 long long cts[3]={};
 for(int c=2;c<q;c++){
    int t=d(1,c);int k=m(negv[t],iv[c]);
    vector<Mat> As=raw?bucket[t]:vector<Mat>{{1,0,0,t}};
    for(Mat A:As){
      Mat U=inv(A);
      for(Mat B:bucket[c]){
        Mat K=mul(mul(U,B),A);
        int s=tr(K);
        for(Mat C:bucket[c]){
          Mat D=scale(k,mul(mul(C,U),B));
          ck(det(D)==t);
          int hits=0;
          for(int lam:{1,negv[1]}){
            if(s!=m(a(1,c),lam))continue;
            if(tr(mul(K,C))==m(m(c,lam),tr(C)))hits++;
          }
          int h=by_dynamics(A,B,C,D);
          ck(hits==h);cts[h]++;
        }
      }
    }
 }
 long long count=cts[0]+cts[1]+cts[2],g=q*(q*q-1);
 ck(count==(q-2)*g*g*(raw?g:1LL));
 cout<<"field "<<q<<(raw?" physical ":" fixed-A ")<<count<<" left triple dimensions 0,1,2 = "<<cts[0]<<" "<<cts[1]<<" "<<cts[2]<<endl;
}
int main(){for(int v:{3,5,7,9,11,13})run(v);}
