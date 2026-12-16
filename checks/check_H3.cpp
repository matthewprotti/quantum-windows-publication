// Brute force through all nonzero F3^8 labels for each perfect F3 gate.
// No matrix elimination, dependency on manuscript trace formula or author software.
// clang++ -O3 -std=c++17 check_H3.cpp -o check_H3
#include <array>
#include <vector>
#include <cassert>
#include <iostream>
using namespace std;
using I = unsigned int;
int wedge(int x, int y) {return (x%3)*(y/3)-(x/3)*(y%3);}
int pair4(I x,I y){return (wedge(x%9,y%9)+wedge(x/9,y/9)+9)%3;}
int pair8(I x,I y){return (pair4(x%81,y%81)+pair4(x/81,y/81))%3;}
int layerCounts[7][3]={},passed[7]={};
void test(array<I,4> g){
 I lo[81],hi[81];
 for(I v=0;v<81;v++){
   I img=0;
   for(I h=1;h<81;h*=3){
     I d=0,t=1;
     for(I w:g){d+=(w/h%3)*(v/t%3);t*=3;}
     img+=(d%3)*h;
   }
   lo[v]=img%9;hi[v]=img/9;
 }
 bool gate[7]={};
 for(int s=0;s<2;s++){
   vector<I> sets[7][23];
   bool can[7][23]={};
   for(I f=1;f<6561;f++){
     I a[24]={};a[10]=f%9;a[11]=f/9%9;a[12]=f/81%9;a[13]=f/729;
     int l=10,r=13;while(!a[l])l++;while(!a[r])r--;
     for(int n=1;n<=6;n++){
       int b=(s+n-1)&1;
       l-=((l&1)!=b);r+=((r&1)==b);
       for(int k=l;k<r;k+=2){
         I key=a[k]+9*a[k+1];a[k]=lo[key];a[k+1]=hi[key];
       }
       l+=!a[l];r-=!a[r]; // invertibility keeps an occupied site on each extremal bond
       if(n>=4)for(int x=r-3;x<=l;x++){
          if(can[n][x])continue;
          for(I h:sets[n][x])if(pair8(f,h)){gate[n]=can[n][x]=true;break;}
          sets[n][x].push_back(f);
       }
     }
   }
   if(s==0)assert(can[4][11]);
   for(int n=4;n<=6;n++)for(int x=10-n-3;x<=10+n+3;x++){
     layerCounts[n][can[n][x]?2:(sets[n][x].empty()?0:1)]++;
   }
 }
 for(int n=4;n<=6;n++)passed[n]+=gate[n];
}
int main(){
 int gates=0;
 for(I a=1;a<81;a++)for(I b=1;b<81;b++){
  if((wedge(a%9,b%9)+9)%3!=2 || (wedge(a/9,b/9)+9)%3!=2)continue;
  vector<I> ort;
  for(I c=1;c<81;c++)if(!pair4(a,c)&&!pair4(b,c))ort.push_back(c);
  for(I c:ort)for(I d:ort){
   if((wedge(c%9,d%9)+9)%3!=2 || (wedge(c/9,d/9)+9)%3!=2)continue;
   test({a,b,c,d});gates++;
  }
 }
 cout<<gates<<" gates; "<<gates*2*6560<<" initial nonzero labels including both parities\n";
 for(int n=4;n<=6;n++){
   cout<<n<<" layers: "<<passed[n]<<" gates with a noncommuting pair. Placements (silent, commuting-only, noncommuting): ";
   for(int q:layerCounts[n])cout<<q<<" ";cout<<"\n";
 }
}
