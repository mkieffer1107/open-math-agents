#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <string>
#include <vector>

using Integer = __uint128_t;

std::string decimal(Integer value) {
    std::string result;
    do {
        result.push_back('0' + value % 10);
        value /= 10;
    } while (value > 0);
    std::reverse(result.begin(), result.end());
    return result;
}

class Search {
public:
    explicit Search(int seed, bool profile) : seed(seed), profile(profile) {
        const int cap = 8 * seed + 100;
        std::vector<bool> is_prime(cap + 1, true);
        for (int p = 2; p * p <= cap; ++p) {
            if (is_prime[p]) {
                for (int i = p * p; i <= cap; i += p) is_prime[i] = false;
            }
        }
        for (int p = 2 * seed - 5; p <= cap; ++p) {
            if (is_prime[p]) primes.push_back(p);
        }
        products.resize(primes.size());
        for (int i = 0; i + tail_count <= int(primes.size()); ++i) {
            Integer denominator = 1;
            Integer numerator = 1;
            for (int r = 1; r <= tail_count; ++r) {
                const Integer p = primes[i + r - 1];
                products[i][r] = {denominator * (p - 1), numerator * p};
                denominator *= p;
                numerator *= p + 1;
            }
        }
        cap_index = std::upper_bound(primes.begin(), primes.end(), 4 * seed) - primes.begin();
        assert(cap_index + tail_count <= int(primes.size()));
    }

    void run(int shard, int shards) {
        const int end = end_index(0, tail_count, seed, 2 * seed - 6);
        stats.count_first = end;
        for (int i = shard; i < end; i += shards) {
            tail[0] = primes[i];
            recurse(1, i + 1, Integer(seed) * primes[i],
                    Integer(2 * seed - 6) * (primes[i] + 1));
        }
        std::cout << "summary " << seed << ' ' << shard << ' ' << shards
                  << ' ' << stats.count_first;
        for (auto count : stats.prefixes) std::cout << ' ' << count;
        std::cout << ' ' << stats.closings << ' ' << stats.squarefree_hits
                  << ' ' << stats.repeated_hits << ' ' << stats.prime_hits << '\n';
    }

private:
    static constexpr int tail_count = 7;
    struct Products { Integer denominator, numerator; };
    struct Stats {
        std::uint64_t count_first = 0;
        std::array<std::uint64_t, tail_count> prefixes{};
        std::uint64_t closings = 0;
        std::uint64_t squarefree_hits = 0;
        std::uint64_t repeated_hits = 0;
        std::uint64_t prime_hits = 0;
    };
    int seed;
    bool profile;
    int cap_index = 0;
    std::vector<int> primes;
    std::vector<std::array<Products, tail_count + 1>> products;
    std::array<int, tail_count - 1> tail{};
    Stats stats;

    int end_index(int first, int remaining, Integer m, Integer sigma) const {
        int end = cap_index;
        while (first < end) {
            const int mid = (first + end) / 2;
            const auto bound = products[mid][remaining];
            const bool possible = sigma * bound.numerator > 2 * m * bound.denominator;
            if (possible) first = mid + 1;
            else end = mid;
        }
        return end;
    }

    void check_candidate(Integer q, int exponent, Integer excess) {
        if (exponent == 1) ++stats.squarefree_hits;
        else ++stats.repeated_hits;
        for (Integer p = 3; p * p <= q; p += 2) {
            if (q % p == 0) return;
        }
        ++stats.prime_hits;
        std::cout << "candidate " << seed;
        for (auto p : tail) std::cout << ' ' << p;
        std::cout << ' ' << decimal(q) << ' ' << exponent << ' ' << decimal(excess) << '\n';
    }

    void close(Integer m, Integer sigma) {
        const Integer deficiency = 2 * m - sigma;
        assert(sigma < 2 * m);
        const Integer excess_limit = 4 * Integer(tail[0]) * tail[1];
        const Integer hi = (sigma - 1) / deficiency;
        const Integer lo = std::max(Integer(tail.back() + 1),
                                    (sigma - excess_limit + deficiency - 1) / deficiency);
        for (Integer q = lo | 1; q <= hi; q += 2) {
            const Integer excess = sigma - deficiency * q;
            assert(0 < excess && excess <= excess_limit);
            check_candidate(q, 1, excess);
        }

        const Integer q = sigma / deficiency + 1;
        if (q <= Integer(tail.back()) || q % 2 == 0) return;
        Integer term = sigma % deficiency;
        if (term == 0) return;
        int exponent = 0;
        while (term < sigma) {
            term *= q;
            ++exponent;
        }
        assert(exponent >= 2);
        const Integer excess = (term - sigma) / (q - 1);
        if (0 < excess && excess <= excess_limit) {
            check_candidate(q, exponent, excess);
        }
    }

    void recurse(int used, int first, Integer m, Integer sigma) {
        ++stats.prefixes[used];
        const int end = end_index(first, tail_count - used, m, sigma);
        if (used == tail_count - 2) {
            stats.closings += end - first;
            if (profile) return;
            for (int i = first; i < end; ++i) {
                const int p = primes[i];
                tail[used] = p;
                close(m * p, sigma * (p + 1));
            }
        } else {
            for (int i = first; i < end; ++i) {
                const int p = primes[i];
                tail[used] = p;
                recurse(used + 1, i + 1, m * p, sigma * (p + 1));
            }
        }
    }
};

int main(int argc, char** argv) {
    if (argc != 5) return 2;
    const int seed = std::atoi(argv[1]);
    const int shard = std::atoi(argv[2]);
    const int shards = std::atoi(argv[3]);
    const std::string mode = argv[4];
    if ((seed != 315 && seed != 1155) || shard < 0 || shard >= shards ||
        (mode != "profile" && mode != "run")) return 2;
    Search(seed, mode != "run").run(shard, shards);
}
