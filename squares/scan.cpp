// Three restricted sums of two squares, OEIS A303656, A308734, A281976.
// Enumerate all offsets, sieve the two-square set in a circular window,
// and fall back to individual integer tests for distant offsets.
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdlib>
#include <cstdint>
#include <ctime>
#include <cstring>
#include <iostream>
#include <vector>
#ifdef NDEBUG
#error "Compile with assertions enabled"
#endif
using namespace std;
using Z=int64_t;
using U=uint64_t;
constexpr Z block=1<<20, cap=1<<30, W=cap/64;
constexpr int period=9*49*121, twos=1<<14;
static_assert(cap%block==0&&block%twos==0);
constexpr int classes=3;
constexpr const char* ids[classes]={"A303656","A308734","A281976"};
using Sources=array<vector<Z>,classes>;
static bool bad2(Z k){
 return k>0&&((k>>countr_zero(U(k)))&3)==3;
}
struct Cross {
 Z step,square,nx,exclude;
};
struct Squares {
 vector<U> bits=vector<U>(W);
 vector<int> primes;
 vector<Cross> cross;
 U wheel[period]{};
 U even[twos/64]{};
 Z start;
 Squares(Z low,Z hi){
    start=max<Z>(0,low/block*block-(cap-block));
    Z limit=1;while(limit*limit<=hi)limit++;
    vector<bool> marked(limit+1);
    for(int p=2;p<=limit;p++)if(!marked[p]){
       for(Z k=Z(p)*p;k<=limit;k+=p)marked[k]=true;
       if(p%4!=3)continue;
       primes.push_back(p);
       Z pp=Z(p)*p;
       if(p<=11){
          for(int k=p;k<period*64;k+=p)
             if(k%pp)wheel[k/64]|=U(1)<<(k%64);
       }
       for(Z h=p;h<=hi;){
          if(h!=p||p>11){
             Z m=start/h+(start%h!=0);
             cross.push_back({h,h*p,h*m,h*p*(m/p+(m%p!=0))});
          }
          if(hi/pp<h)break;
          h*=pp;
       }
    }
    // For a fixed low residue the odd part modulo four only varies
    // at multiples of 2^(14-1). Fill these two positions explicitly.
    for(int j=1;j<twos;j++)if(j!=twos/2&&bad2(j))
        even[j>>6]|=U(1)<<(j&63);
 }
 void make(Z l){
    U* b=&bits[(l/64)&(W-1)];
    for(int i=0;i<block/64;){
       int u=(l/64+i)%period;
       int k=min<int>(period-u,block/64-i);
       memcpy(b+i,wheel+u,8*k);
       i+=k;
    }
    for(int i=0;i<block/64;i+=twos/64){
       for(int j=0;j<twos/64;j++)b[i+j]|=even[j];
       if(bad2(l+64*i))b[i]|=1;
       if(bad2(l+64*i+twos/2))b[i+twos/128]|=1;
    }
    for(auto& c:cross){
        Z j=c.nx-l,e=c.exclude-l;
        while(j<block){
           Z bound=min(e,block);
           for(;j<bound;j+=c.step)b[j>>6]|=U(1)<<(j&63);
           if(e>=block)break;
           j+=c.step;
           e+=c.square;
        }
        c.nx=l+j;c.exclude=l+e;
    }
 }
 U slice(Z j)const{
    if(j<=-64)return ~U(0);
    Z pos=(j>>6)&(W-1);
    int r=j&63;
    U u=bits[pos];
    if(r)u=(u>>r)|(bits[(pos+1)&(W-1)]<<(64-r));
    if(j<0)u|=(U(1)<<-j)-1;
    return u;
 }
 bool possible(Z j)const{return !(bits[(j>>6)&(W-1)]>>(j&63)&1);}
 bool trial(Z x)const{
    if(x==0)return true;
    if(bad2(x))return false;
    for(Z p:primes){
       if(p*p>x)break;
       if(x%p==0){
          int e=0;
          do{++e;x/=p;}while(x%p==0);
          if(e%2)return false;
       }
    }
    return true;
 }
};
static Z sq(Z x){return x*x;}
static Sources offsets(Z hi){
 Sources f;
 for(Z a=1;a<=hi;a*=3)for(Z b=1;a+b<=hi;b*=5)f[0].push_back(a+b);
 for(Z a=1;sq(a)<=hi;a*=2)for(Z x=a;sq(x)<=hi;x*=3)
 for(Z b=1;sq(x)+sq(b)<=hi;b*=2)for(Z y=b;sq(x)+sq(y)<=hi;y*=5)
   f[1].push_back(sq(x)+sq(y));
 for(Z t=0;sq(sq(t))<=hi;t++){
    Z x=sq(t);
    for(Z u=t;;u++){
       Z v=sq(u)-x,y=v/24;
       Z total=sq(x)+sq(y);
       if(total>hi)break;
       if(v%24==0)f[2].push_back(total);
    }
 }
 for(auto &s:f){
    sort(s.begin(),s.end());s.erase(unique(s.begin(),s.end()),s.end());
 }
 return f;
}
struct Stats{
 Z count=0,scaled=0,slow=0,far=0,record=0,at=0;
};
static Stats st[classes];
static bool check(const Squares& S,int r,const vector<Z>& f,Z lo,Z hi, int use=60){
 lo=max<Z>(lo,r==2?0:2);
 if(lo>hi)return true;
 auto& c=st[r];
 c.count+=hi-lo+1;
 for(Z i=lo&~63LL;i<=hi;i+=64){
    U a=~U(0);
    if(i<lo)a<<=lo-i;
    if(i+63>hi)a&=(U(1)<<(hi+1-i))-1;
    // Scaling by 2 preserves the two smooth terms in A308734.
    // Scaling by 4 preserves x and x+24y being squares for A281976.
    // Keep the base cases 4 in the former and 0 in the latter.
    if(r>0){
       U skip=r==1?0x1111111111111111ULL:0x0001000100010001ULL;
       if(i==0)skip&=r==1?~U(17):~U(1);
       c.scaled+=popcount(a&skip);a&=~skip;
    }
    size_t k=0;
    for(;k<f.size()&&k<size_t(use)&&f[k]<=cap-block;k++){
       a&=S.slice(i-f[k]);
       if(!a)break;
    }
    while(a){
       Z n=i+countr_zero(a);a&=a-1;
       ++c.slow;
       bool outer=false,ok=false;
       for(size_t h=k;h<f.size()&&f[h]<=n;h++){
          Z d=f[h];
          if(d>cap-block&&!outer){outer=true;++c.far;}
          if(outer?S.trial(n-d):S.possible(n-d)){
             ok=true;
             if(Z(h+1)>c.record){
                c.record=h+1;c.at=n;
                cout<<"record "<<ids[r]<<" "<<n<<" offset "<<d<<" depth "<<h+1<<endl;
             }
             break;
          }
       }
       if(!ok){cout<<"CANDIDATE "<<ids[r]<<" "<<n<<endl;return false;}
    }
 }
 return true;
}
int main(int argc,char**argv){
 if(argc!=3&&argc!=4)return 1;
 Z low=atoll(argv[1]),hi=atoll(argv[2]);
 assert(0<=low&&low<=hi&&hi<=1000000000000LL);
 int use=argc==4?atoi(argv[3]):60;assert(0<=use);
 Squares S(low,hi);
 auto f=offsets(hi);
 cout<<"range "<<low<<" "<<hi<<" offsets";
 for(auto& x:f)cout<<" "<<x.size();
 cout<<endl;
 auto status=[&](Z n){
    cout<<"through "<<n<<" CPU "<<clock()/double(CLOCKS_PER_SEC);
    for(auto& a:st)cout<<" | "<<a.count<<" "<<a.scaled<<" "<<a.slow<<" "<<a.far<<" "<<a.record<<" "<<a.at;
    cout<<endl;
 };
 for(Z l=S.start;l<=hi;l+=block){
    S.make(l);
    Z upper=min(hi,l+block-1);
    if(l+block<=low)continue;
    if(l==0||l==S.start||upper==hi||l%(1024*block)==0){
       for(Z j=l;j<=upper;j+=l==0?1:21421)assert(S.possible(j)==S.trial(j));
    }
    for(int r=0;r<classes;r++)
       if(!check(S,r,f[r],max(low,l),upper,use))return 5;
    if((l/block)%4096==4095)status(upper);
 }
 status(hi);
 for(int r=0;r<classes;r++)assert(st[r].count==max<Z>(0,hi-max<Z>(low,r==2?0:2)+1));
 cout<<"complete"<<endl;
 return 0;
}
