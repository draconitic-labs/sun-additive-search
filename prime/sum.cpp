// Exhaustive additive check of OEIS A304081. Each bit tracks n=2v+r for one parity.
// Odd primes 2j+1 come from an ordinary segmented Eratosthenes sieve.
// For each odd squarefree t=2^k+5^m, match j=v-(t+1)/2 or j=v-t.
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <ctime>
#include <cstring>
#include <fstream>
#include <iostream>
#include <vector>
#ifdef NDEBUG
#error "Compile with assertions enabled"
#endif
using namespace std;
using Z=int64_t;
using U=uint64_t;
constexpr Z block=1<<22, cap=1<<30, W=cap/64, span=1<<18;
static_assert(block%span==0&&cap%block==0);
constexpr int wheel=3*5*7*11;
struct Sieve {
 vector<int> primes;
 vector<Z> next;
 U marked[wheel]{};
 vector<U> bits=vector<U>(W,~U(0));
 Z start;
 explicit Sieve(Z low,Z high) {
    // Include a complete previous window at restarts.
    start=max<Z>(0,low/block*block-(cap-block));
    int limit=1;while(Z(limit)*limit<=high)limit++;
    vector<bool> crossed(limit+1);
    for(int p=2;p<=limit;p++)if(!crossed[p]){
       for(Z j=Z(p)*p;j<=limit;j+=p)crossed[j]=true;
       primes.push_back(p);
       Z j=(Z(p)*p-1)/2;
       if(j<start)j+=((start-1-j)/p+1)*p;
       next.push_back(j);
    }
    for(int p:{3,5,7,11})for(int j=p/2;j<wheel*64;j+=p)marked[j>>6]|=U(1)<<(j&63);
 }
 void make(Z bottom){
    assert(bottom>=start&&bottom%block==0);
    U* b=&bits[(bottom/64)&(W-1)];
    for(int i=0;i<block/64;){
       int k=(bottom/64+i)%wheel;
       int d=min<int>(wheel-k,block/64-i);
       memcpy(b+i,marked+k,8*d);
       i+=d;
    }
    if(bottom==0){
       b[0]|=1;
       for(int p:{3,5,7,11})b[0]&=~(U(1)<<(p/2));
    }
    for(Z l=0;l<block;l+=span){
       U* c=b+l/64;
       for(size_t i=5;i<primes.size();i++){
          Z p=primes[i];
          if(p*p>2*(bottom+l+span))break;
          Z k=next[i]-bottom-l;
          for(;k<span;k+=p)c[k>>6]|=U(1)<<(k&63);
          next[i]=bottom+l+k;
       }
    }
 }
 bool freeSquare(Z t)const{
    for(Z p:primes){Z u=p*p;if(u>t)break;if(t%u==0)return false;}
    return true;
 }
 bool trial(Z x)const{
    if(x<2)return false;
    for(Z p:primes){if(p*p>x)break;if(x%p==0)return false;}
    return true;
 }
 U slice(Z j)const{
    if(j<=-64)return ~U(0);
    Z w=(j>>6)&(W-1);
    unsigned s=j&63;
    U low=bits[w];
    U a=s?(low>>s)|(bits[(w+1)&(W-1)]<<(64-s)):low;
    return j<0?a|((U(1)<<(-j))-1):a;
 }
 bool hit(Z j)const{return !(bits[(j>>6)&(W-1)]>>(j&63)&1);}
};
vector<Z> offsets[2];
Z deepest[2]={},last[2]={},checked[2]={},sparse[2]={},fallback[2]={};
void prepare(const Sieve& table,Z high){
 for(Z a=2;a<high;a*=2)for(Z b=1;a+b<=high;b*=5){
    Z t=a+b;
    if(table.freeSquare(t)){
       offsets[0].push_back((t+1)/2);
       if(2*t<high)offsets[1].push_back(t);
    }
 }
 for(auto& o:offsets){
   sort(o.begin(),o.end());
   o.erase(unique(o.begin(),o.end()),o.end());
 }
}
void check(const Sieve& table,Z l,Z u,int r){
 if(l>=u)return;
 auto& off=offsets[r];
 checked[r]+=u-l;
 for(Z i=(l>>6)<<6;i<u;i+=64){
   U z=~U(0);
   if(i<l)z<<=(l-i);
   if(i+64>u)z&=(U(1)<<(u-i))-1;
   size_t k=0;
   // Stop in the dense loop when only isolated cases remain.
   for(;k<off.size()&&k<144;k++){
      Z d=off[k];
      if(d>cap-block)break;
      z&=table.slice(i-d);
      if(!z)break;
   }
   if(!z)continue;
   while(z){
      Z v=i+__builtin_ctzll(z);z&=z-1;
      sparse[r]++;
      bool ok=false,outside=false;
      size_t b=k;
      for(;b<off.size();b++){
        Z d=off[b],j=v-d;
        if(j<1)break;
        if(d>cap-block){
          if(!outside){fallback[r]++;outside=true;}
          if(table.trial(2*j+1)){ok=true;break;}
        }else if(table.hit(j)){ok=true;break;}
      }
      if(!ok){
        cout<<"CANDIDATE "<<2*v+r<<" after "<<b<<" shifts"<<endl;
        exit(5);
      }
      if(Z(b+1)>deepest[r]){deepest[r]=b+1;last[r]=2*v+r;}
   }
 }
}
int main(int argc,char** argv){
 if(argc!=3)return 1;
 Z low=atoll(argv[1]),high=atoll(argv[2]);
 assert(low>=8&&low<=high&&high<=10000000000000LL);
 Z l0=low/2;
 Sieve table(l0,high);
 prepare(table,high);
 cout<<"range "<<low<<" "<<high<<" shifts "<<offsets[0].size()<<" "<<offsets[1].size()<<endl;
 auto print=[&](Z j){
    cout<<"through "<<j<<" cpu "<<clock()/double(CLOCKS_PER_SEC);
    for(int r:{0,1})cout<<" | "<<checked[r]<<" sparse "<<sparse[r]<<" outside "<<fallback[r]<<" deep "<<deepest[r]<<" at "<<last[r];
    cout<<endl;
 };
 for(Z b=table.start;b<=high/2;b+=block){
   table.make(b);
   if(b+block<=l0)continue;
   if(b==0)for(Z j=0;j<min<Z>(block,(high+1)/2);j+=47)assert(table.hit(j)==table.trial(2*j+1));
   for(int r:{0,1})check(table,max(b,(low+1-r)/2),min(b+block,(high-r)/2+1),r);
   if((b/block)%512==511)print(2*(b+block)-1);
 }
 print(high);
 assert(checked[0]+checked[1]==high-low+1);
 cout<<"complete "<<(high-low+1)<<endl;
 return 0;
}
