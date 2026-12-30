// Independent tests of the offsets, prime bits, circular buffer and shift masks.
#define main search_main
#include "sum.cpp"
#undef main
#include <set>
#include <array>
using namespace std;

static void small(Z hi){
 vector<unsigned char> prime(hi+1,1),squarefree(hi+1,1);
 prime[0]=prime[1]=squarefree[0]=0;
 for(Z i=2;i*i<=hi;i++){
    for(Z j=i*i;j<=hi;j+=i)prime[j]=0;
    for(Z j=i*i;j<=hi;j+=i*i)squarefree[j]=0;
 }
 array<set<Z>,2> literal;
 for(int r:{0,1})for(Z b=1;b<=hi;b*=5)for(Z a=1;a<=hi;a*=2){
    Z d=a+(1+r)*b;
    if(d<=hi&&squarefree[d]&&(d%2!=r))literal[r].insert(d);
 }
 Sieve S(0,hi);
 prepare(S,hi);
 for(int r:{0,1}){
    set<Z> d;
    for(Z i:offsets[r])d.insert(2*i-1+r);
    assert(d==literal[r]);
    cout<<"offsets agree "<<r<<" "<<d.size()<<endl;
 }
 for(Z l=0;l<=hi/2;l+=block){
    S.make(l);
    for(Z j=l;j<l+block&&2*j+1<=hi;j++){
       assert(S.hit(j)==bool(prime[2*j+1]));
       if(j%71==0){
          U a=S.slice(j-63);
          for(int k=0;k<64;k++){
             Z x=2*(j-63+k)+1;
             assert(bool(a>>k&1)==(x<3||!prime[x]));
          }
       }
    }
    for(int r:{0,1})check(S,max<Z>(l,(9-r)/2),min(l+block,(hi-r)/2+1),r);
 }
 // Literal search from the original form, allowing both exponents to be zero.
 for(Z n=8;n<=hi;n++){
    bool ok=false;
    for(Z t:literal[n%2]){
       if(t+3>n)break;
       if(prime[n-t]){ok=true;break;}
    }
    assert(ok);
 }
 assert(checked[0]+checked[1]==hi-7);
 cout<<"full sieve and direct witnesses agree through "<<hi<<endl;
}

static void window(Z lo,Z hi){
 Sieve S(lo/2,hi);
 Z n=0;
 for(Z l=S.start;l<=hi/2;l+=block){
    S.make(l);
    if(l+block<=lo/2)continue;
    for(Z d:{Z(2),Z(63),Z(64),Z(65),block-3,cap-block-1,cap-block}){
       for(Z j=max(l,lo/2);j<=hi/2&&j<l+block;j+=131071){
          Z i=(j&~Z(63))-d;
          U b=S.slice(i);
          for(int k:{0,1,30,62,63}){
             Z x=2*(i+k)+1;
             if(x>hi)continue;
             bool t=S.trial(x);
             assert(bool(b>>k&1)==!t);
             if(i+k>=0)assert(S.hit(i+k)==t);
             ++n;
          }
       }
    }
 }
 cout<<"trial tests agree "<<lo<<" "<<hi<<" "<<n<<endl;
}

int main(){
 small(16777229);
 window(2*cap-1000001,2*cap+1000003);
 window(999990000000LL,1000000000000LL);
}
