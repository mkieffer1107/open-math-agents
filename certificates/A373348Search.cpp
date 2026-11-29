// Verify the digit interval for p >= 13 and record a compositeness witness
// for each candidate q. The output writes q as 10^p plus a signed offset.
#include <gmpxx.h>
#include <algorithm>
#include <cmath>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>

struct Interval { mpq_class lo, hi; };

// Bound log(u) for 1 <= u <= 2 by its atanh series and a geometric tail.
static Interval unit_log(unsigned num, unsigned den) {
    mpq_class z(num - den, num + den);
    z.canonicalize();
    mpq_class z2 = z*z, power = z, sum = 0;
    constexpr unsigned terms = 36;
    for (unsigned j = 0; j < terms; ++j) {
        sum += 2*power / (2*j + 1);
        power *= z2;
    }
    return {sum, sum + 2*power / ((2*terms + 1)*(1-z2))};
}

static Interval integer_log(unsigned p, const Interval& log2) {
    unsigned k = 0, pow2 = 1;
    while (pow2 <= p/2) { pow2 *= 2; ++k; }
    auto u = unit_log(p, pow2);
    return {u.lo + k*log2.lo, u.hi + k*log2.hi};
}

enum class Magnitude { below, inside, above };

// The quantity enclosed is log(p^(p-1)*q^(q-1)/10^(pq)), q=10^p+d.
// For |x|<=1/2, |log(1+x)-x|<=x^2. With x=d/10^p and q<=2*10^p,
// the error in replacing (q-1)*log(1+x) by d is <= (3*d^2+|d|)/10^p.
static Magnitude magnitude(long d, const mpz_class& base, const Interval& c, const Interval& log10) {
    mpz_class delta=d, absd=abs(delta);
    if (2*absd>base) throw std::runtime_error("offset out of range");
    mpq_class error(3*delta*delta+absd, base);
    error.canonicalize();
    mpq_class lower=c.lo+d-error, upper=c.hi+d+error;
    if (upper < -log10.hi) return Magnitude::below;
    if (lower >= 0) return Magnitude::above;
    if (lower >= -log10.lo && upper < 0) return Magnitude::inside;
    throw std::runtime_error("refine rational logarithm bounds");
}

static std::vector<unsigned> prime_list(unsigned limit) {
    std::vector<bool> sieve(limit+1, true);
    std::vector<unsigned> result;
    for (unsigned j=2; j<=limit; ++j) {
        if (!sieve[j]) continue;
        result.push_back(j);
        if (j<=limit/j) for (unsigned i=j*j; i<=limit; i+=j) sieve[i]=false;
    }
    return result;
}

static unsigned long ten_power_mod(unsigned exponent, unsigned prime) {
    unsigned long a=10, result=1;
    while (exponent) {
        if (exponent & 1) result=result*a%prime;
        a=a*a%prime;
        exponent/=2;
    }
    return result;
}

static bool strong_witness(unsigned a, const mpz_class& q) {
    mpz_class m=q-1, x, base=a;
    const auto s=mpz_scan1(m.get_mpz_t(), 0);
    mpz_tdiv_q_2exp(m.get_mpz_t(), m.get_mpz_t(), s);
    mpz_powm(x.get_mpz_t(), base.get_mpz_t(), m.get_mpz_t(), q.get_mpz_t());
    if (x==1 || x==q-1) return false;
    for (mp_bitcnt_t j=1; j<s; ++j) {
        x=(x*x)%q;
        if (x==q-1) return false;
        if (x==1) return true;
    }
    return true;
}

// For very large exponents, a product gcd tests many trial factors together.
// A short Pollard p-1 stage can then find factors before modular exponentiation
// to the full candidate length. Any returned divisor is checked exactly.
static mpz_class medium_factor(const mpz_class& q) {
    static const mpz_class primorial=[] {
        mpz_class product;
        mpz_primorial_ui(product.get_mpz_t(),10000000);
        return product;
    }();
    mpz_class factor;
    mpz_gcd(factor.get_mpz_t(),q.get_mpz_t(),primorial.get_mpz_t());
    if (factor>1 && factor<q) return factor;
    static const mpz_class exponent=[] {
        mpz_class value=1;
        for (unsigned ell: prime_list(4096)) {
            unsigned power=ell;
            while (power<=4096/ell) power*=ell;
            value*=power;
        }
        return value;
    }();
    mpz_class power, two=2;
    mpz_powm(power.get_mpz_t(),two.get_mpz_t(),exponent.get_mpz_t(),q.get_mpz_t());
    --power;
    mpz_gcd(factor.get_mpz_t(),q.get_mpz_t(),power.get_mpz_t());
    return factor>1 && factor<q ? factor : mpz_class(1);
}

static std::string classify(unsigned p, long d, const mpz_class& base, const std::vector<unsigned>& primes) {
    mpz_class q=base+d;
    for (unsigned ell: primes) {
        if ((static_cast<long>(ten_power_mod(p,ell))+d)%static_cast<long>(ell)==0 && q>ell)
            return "factor="+std::to_string(ell);
    }
    if (p>60000) {
        auto factor=medium_factor(q);
        if (factor>1) return "factor="+factor.get_str();
    }
    for (auto a: {2u,3u,5u,7u,11u,13u,17u,19u,23u})
        if (strong_witness(a,q)) return "MR="+std::to_string(a);
    return mpz_probab_prime_p(q.get_mpz_t(),35) ? "PRIME_CANDIDATE" : "NEEDS_COMPOSITE_WITNESS";
}

int main(int argc, char** argv) {
    if (argc!=3) throw std::runtime_error("supply first and last smaller prime to test");
    unsigned first=std::stoul(argv[1]), last=std::stoul(argv[2]);
    if (first<13 || last<first || last>1000000) throw std::runtime_error("invalid search range");
    auto log2=unit_log(2,1), log10=integer_log(10,log2);
    auto trial=prime_list(32000);
    for (unsigned p: prime_list(last)) {
        if (p<first) continue;
        mpz_class base;
        mpz_ui_pow_ui(base.get_mpz_t(),10,p);
        auto logp=integer_log(p,log2);
        Interval c={(p-1)*logp.lo-p*log10.hi, (p-1)*logp.hi-p*log10.lo};
        // This estimate sets the starting point only. Both endpoints are proved below.
        long guess=static_cast<long>(std::floor(-c.lo.get_d()));
        long lo=guess-5, hi=guess+3;
        if (magnitude(lo,base,c,log10)!=Magnitude::below || magnitude(hi,base,c,log10)!=Magnitude::above)
            throw std::runtime_error("unsuitable bracket for p="+std::to_string(p));
        // The global algebraic bound gives q>base-2p^2; the ratio increases for q>=base/2.
        if (base < 4*mpz_class(p)*p || base+2*lo < 0) throw std::runtime_error("monotonicity range");
        std::cout << p << '\t' << lo << '\t' << hi;
        for (long d=lo+1; d<hi; ++d) {
            if (magnitude(d,base,c,log10)==Magnitude::inside)
                std::cout << '\t' << d << ':' << classify(p,d,base,trial);
        }
        std::cout << std::endl;
    }
}
