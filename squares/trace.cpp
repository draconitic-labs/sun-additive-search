// Exclude every earlier remainder at each reported record by literal
// two-square enumeration. This checker uses no prime table or congruences.
#include <cstdint>
#include <iostream>
using Z = int64_t;

static bool possible(Z r) {
    Z lo = 0, hi = 1000001;
    while (hi-lo > 1) {
        Z m = (lo+hi)/2;
        if (m*m <= r) lo=m;
        else hi=m;
    }
    Z x=0, y=lo;
    while (x<=y) {
        Z s=x*x+y*y;
        if (s==r) return true;
        if (s<r) ++x;
        else --y;
    }
    return false;
}

int main() {
    Z r, count=0;
    while (std::cin >> r) {
        if (r<0 || r>1000000000000LL || possible(r)) {
            std::cerr<<"unexpected remainder "<<r<<"\n";
            return 1;
        }
        ++count;
    }
    if (!std::cin.eof() || count==0) return 2;
    std::cout<<"earlier offsets excluded "<<count<<"\n";
}
