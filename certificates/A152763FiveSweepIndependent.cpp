// Independent 5-adic inversion of the 18-digit prefix search.
#include <gmpxx.h>
#include <array>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>

using U = std::uint64_t;
using W = unsigned __int128;
constexpr U P = 1953125;                 // 5^9
constexpr U Q = 9765625;                 // 5^10
constexpr U M = 7450580596923828125ULL;  // 5^27

U product(U a,U b) { return static_cast<U>(W(a)*b%M); }
U powMod(U a,U e) {
    U result=1;
    while (e) {
        if (e%2) result=product(result,a);
        a=product(a,a); e/=2;
    }
    return result;
}
bool digitsEven(U w) {
    while(w) {
        if ((w%5)%2) return false;
        w/=5;
    }
    return true;
}
bool noCarry(mpz_class x,unsigned bound) {
    for (unsigned j=1;j<=bound;++j) {
        mpz_tdiv_q_ui(x.get_mpz_t(),x.get_mpz_t(),5);
        if (mpz_odd_p(x.get_mpz_t())) return false;
        if (x==0) break;
    }
    return true;
}
int main(int argc,char**argv) {
    if(argc!=3) return 2;
    unsigned shard=std::stoul(argv[1]),count=std::stoul(argv[2]);
    if(shard>=count || count==0) return 2;
    const U w=powMod(16,P)-1, ww=product(w,w);
    if (w%Q || (w/Q)%5==0) throw std::logic_error("order of sixteen");
    std::vector<U> words;
    for (U a=0;a<P;++a) if(digitsEven(a)) words.push_back(a);
    if(words.size()!=19683) throw std::logic_error("word count");
    mpz_class huge;
    mpz_ui_pow_ui(huge.get_mpz_t(),5,96);
    huge*=2;
    U aPower=powMod(16,shard), jump=powMod(16,count), leaves=0, passed27=0;
    bool comma=false;
    std::cout<<"{\"shard\":"<<shard<<",\"exceptions\":[";
    for(U a=shard;a<P;a+=count,aPower=product(aPower,jump)) {
        U x=static_cast<U>((W(8)*aPower+M-4)%M);
        if(!digitsEven(x%Q)) continue;
        U h=(x/Q)%P;
        U slope=static_cast<U>((W(8)*aPower%P)*(w/Q%P)%P);
        mpz_class inv,den=P,source=slope;
        if(!mpz_invert(inv.get_mpz_t(),source.get_mpz_t(),den.get_mpz_t())) throw std::logic_error("non-unit slope");
        U inverse=inv.get_ui();
        for(U word:words) {
            ++leaves;
            U b=((word+P-h)%P)*inverse%P;
            U choose=b*(b ? b-1 : 0)/2;
            U expansion=static_cast<U>((W(1)+product(w,b)+product(ww,choose))%M);
            U power=product(aPower,expansion);
            U low=static_cast<U>((W(8)*power+M-4)%M);
            if ((low/Q)%P!=word) throw std::logic_error("inverse mismatch");
            if (!digitsEven(low/(P*Q))) continue;
            ++passed27;
            U t=a+P*b;
            mpz_class z=2;
            mpz_powm_ui(z.get_mpz_t(),z.get_mpz_t(),4*t+3,huge.get_mpz_t());
            z=(z+huge-4)%huge;
            if(!noCarry(z,96)) continue;
            if(t>10000) throw std::runtime_error("unresolved large exponent");
            mpz_ui_pow_ui(z.get_mpz_t(),2,4*t+3);
            if(!noCarry(z-4,4*t+3)) continue;
            if(comma) std::cout<<',';
            std::cout<<t; comma=true;
        }
    }
    std::cout<<"],\"leaves\":"<<leaves<<",\"passed_27_digits\":"<<passed27<<"}\n";
}
