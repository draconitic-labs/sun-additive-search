// Direct representation test and independent offset enumeration.
#define main search_main
#include "scan.cpp"
#undef main
#include <set>
using namespace std;
int main(int argc,char**argv){
 assert(argc==2);
 Z hi=atoll(argv[1]);
 assert(0<hi&&hi<=50000000);
 vector<unsigned char> good(hi+1);
 array<set<Z>,3> f;
 auto power=[](Z x,Z p){
    if(!x)return false;
    while(x%p==0)x/=p;
    return x==1;
 };
 auto smooth=[&](Z x,Z p){
    return x&&power(x>>countr_zero(U(x)),p);
 };
 vector<Z> three,five;
 for(Z i=1;i<=hi;i++){
    if(power(i,3))three.push_back(i);
    if(power(i,5))five.push_back(i);
 }
 for(Z a:three)for(Z b:five)if(a+b<=hi)f[0].insert(a+b);
 vector<unsigned char> square(hi+24*int(hi<1000?1000:hi/20+1)+1);
 for(Z i=0;i*i<(Z)square.size();i++)square[i*i]=1;
 for(Z a=0;a*a<=hi;a++)for(Z b=0;a*a+b*b<=hi;b++){
    Z t=a*a+b*b;good[t]=1;
    if(smooth(a,3)&&smooth(b,5))f[1].insert(t);
    if(square[a]&&square[a+24*b])f[2].insert(t);
 }
 auto src=offsets(hi);
 for(int r=0;r<3;r++){
    assert(src[r]==vector<Z>(f[r].begin(),f[r].end()));
    cout<<"offsets agree "<<ids[r]<<" "<<src[r].size()<<endl;
 }
 Squares S(0,hi);
 for(Z j=0;j<=hi;j+=block){
    S.make(j);
    for(Z i=j;i<=hi&&i<j+block;i++){
       assert(S.possible(i)==bool(good[i]));
       assert(S.trial(i)==bool(good[i]));
       if(i%127==0){
          U a=S.slice(i-63);
          for(int b=0;b<64;b++){
             Z v=i-63+b;
             assert(((a>>b)&1)==(v<0||!good[v]));
          }
       }
    }
 }
 cout<<"full sieve agrees through "<<hi<<endl;
}
