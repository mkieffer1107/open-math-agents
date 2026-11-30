#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <string>
#include <vector>
#include <gmpxx.h>

using Integer = __uint128_t;
using BigInt = mpz_class;
using Unit = std::uint64_t;

constexpr Unit scale = Unit(1) << 61;
constexpr int scale_bits = 61;
constexpr int highest_table_exponent = 7;

struct Interval {
    Unit low;
    Unit high;
};

using PrimeIntervals = std::array<Interval, highest_table_exponent + 1>;

Interval rational_interval(Integer numerator, Integer denominator) {
    const Integer scaled = numerator * scale;
    return {Unit(scaled / denominator), Unit((scaled + denominator - 1) / denominator)};
}

Interval multiply(Interval left, Interval right) {
    const Integer low = Integer(left.low) * right.low;
    const Integer high = Integer(left.high) * right.high + scale - 1;
    return {Unit(low >> scale_bits), Unit(high >> scale_bits)};
}

PrimeIntervals divisor_indices(Unit p) {
    PrimeIntervals result;
    const Interval saturation = rational_interval(p, p - 1);
    result[0] = saturation;
    Unit denominator = p - 1;
    for (int exponent = 1; exponent <= highest_table_exponent; ++exponent) {
        denominator = denominator > scale / p ? scale + 1 : denominator * p;
        const Interval tail = rational_interval(1, denominator);
        result[exponent] = {saturation.low - tail.high, saturation.high - tail.low};
    }
    return result;
}

class Search {
public:
    explicit Search(int seed) : seed(seed), seed_ratio(rational_interval(2 * seed - 6, seed)) {
        const int cap = 8 * seed + 100;
        const int closure_cap = (2 * seed - 4) * (2 * seed - 4);
        std::vector<bool> is_prime(closure_cap + 1, true);
        is_prime[0] = is_prime[1] = false;
        for (int p = 2; p * p <= closure_cap; ++p) {
            if (is_prime[p]) {
                for (int i = p * p; i <= closure_cap; i += p) is_prime[i] = false;
            }
        }
        prime_counts.resize(closure_cap + 1);
        for (int i = 1; i <= closure_cap; ++i) {
            prime_counts[i] = prime_counts[i - 1] + is_prime[i];
            if (is_prime[i]) terminal_primes.push_back(i);
        }
        divisor_ratio.reserve(terminal_primes.size());
        for (int p : terminal_primes) divisor_ratio.push_back(divisor_indices(p));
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
                denominator *= p - 1;
                numerator *= p;
            }
        }
        cap_index = std::upper_bound(primes.begin(), primes.end(), 4 * seed) - primes.begin();
        assert(cap_index + tail_count <= int(primes.size()));
    }

    void run(int shard, int shards) {
        const int end = end_index(0, tail_count, 2 * seed - 6, seed);
        stats.count_first = end;
        for (int i = 0; i < end; ++i) {
            tail[0] = primes[i];
            const Integer m = Integer(seed) * primes[i];
            const Integer sigma = Integer(2 * seed - 6) * (primes[i] + 1);
            const int second_end = end_index(i + 1, tail_count - 1,
                Integer(2 * seed - 6) * primes[i], Integer(seed) * (primes[i] - 1));
            for (int j = i + 1; j < second_end; ++j) {
                if ((i + j * (cap_index + 1)) % shards != shard) continue;
                tail[1] = primes[j];
                recurse(2, j + 1, m * primes[j], sigma * (primes[j] + 1),
                        Integer(primes[i] - 1) * (primes[j] - 1));
            }
        }
        std::cout << "summary " << seed << ' ' << shard << ' ' << shards
                  << ' ' << stats.count_first;
        for (auto count : stats.prefixes) std::cout << ' ' << count;
        std::cout << ' ' << stats.closings << ' ' << stats.integer_positions
                  << ' ' << stats.prime_supports << ' ' << stats.max_width
                  << ' ' << stats.support_classes << ' ' << stats.boxes
                  << ' ' << stats.small_excess << ' ' << stats.max_exponent
                  << ' ' << stats.exact_upper << ' ' << stats.exact_lower << '\n';
    }

private:
    static constexpr int tail_count = 7;
    struct Products { Integer denominator, numerator; };
    struct Stats {
        std::uint64_t count_first = 0;
        std::array<std::uint64_t, tail_count> prefixes{};
        std::uint64_t closings = 0;
        std::uint64_t integer_positions = 0;
        std::uint64_t prime_supports = 0;
        std::uint64_t max_width = 0;
        std::uint64_t support_classes = 0;
        std::uint64_t boxes = 0;
        std::uint64_t small_excess = 0;
        int max_exponent = 0;
        std::uint64_t exact_upper = 0;
        std::uint64_t exact_lower = 0;
    };
    int seed;
    Interval seed_ratio;
    int cap_index = 0;
    std::vector<int> primes;
    std::vector<int> terminal_primes;
    std::vector<int> prime_counts;
    std::vector<PrimeIntervals> divisor_ratio;
    std::vector<std::array<Products, tail_count + 1>> products;
    std::array<int, tail_count> tail{};
    std::array<int, tail_count> exponent{};
    std::array<const PrimeIntervals*, tail_count> ratios{};
    Stats stats;

    int end_index(int first, int remaining, Integer numerator, Integer denominator) const {
        int end = cap_index;
        while (first < end) {
            const int mid = (first + end) / 2;
            const auto bound = products[mid][remaining];
            const bool possible = numerator * bound.numerator > 2 * denominator * bound.denominator;
            if (possible) first = mid + 1;
            else end = mid;
        }
        return end;
    }

    BigInt exact_margin(unsigned saturated) const {
        BigInt n = seed;
        BigInt sigma = 2 * seed - 6;
        for (int i = 0; i < tail_count; ++i) {
            const int p = tail[i];
            if (saturated & (1u << i)) {
                n *= p - 1;
                sigma *= p;
            } else {
                BigInt power;
                mpz_ui_pow_ui(power.get_mpz_t(), p, exponent[i]);
                n *= power;
                sigma *= (p * power - 1) / (p - 1);
            }
        }
        return sigma - 2 * n;
    }

    void box(unsigned free, int limit, Unit cutoff) {
        ++stats.boxes;
        Interval lower = seed_ratio;
        Interval upper = seed_ratio;
        int next = -1;
        for (int i = 0; i < tail_count; ++i) {
            const bool is_free = free & (1u << i);
            const Interval factor = (*ratios[i])[std::min(highest_table_exponent, exponent[i])];
            lower = multiply(lower, factor);
            upper = multiply(upper, is_free ? (*ratios[i])[0] : factor);
            if (is_free && (next < 0 || exponent[i] < exponent[next])) next = i;
        }
        if (upper.high <= 2 * scale) return;
        if (upper.low <= 2 * scale) {
            ++stats.exact_upper;
            if (exact_margin(free) <= 0) return;
        }
        if (lower.low >= cutoff) return;
        if (lower.high >= 2 * scale) {
            ++stats.exact_lower;
            const BigInt excess = exact_margin(0);
            if (excess >= 0) {
                if (excess > 0 && excess <= limit) {
                    ++stats.small_excess;
                    std::cout << "candidate " << seed;
                    for (const int p : tail) std::cout << ' ' << p;
                    for (const int a : exponent) std::cout << ' ' << a;
                    std::cout << ' ' << excess << '\n';
                }
                return;
            }
        }
        assert(next >= 0);
        box(free & ~(1u << next), limit, cutoff);
        ++exponent[next];
        stats.max_exponent = std::max(stats.max_exponent, exponent[next]);
        box(free, limit, cutoff);
        --exponent[next];
    }

    void close(Integer m, Integer sigma, Integer saturated_denominator) {
        const Integer deficiency = 2 * m - sigma;
        assert(sigma < 2 * m);
        const int s = 2 * seed - 6;
        const int difference = tail[1] - tail[0];
        const int h = 6 + std::max((11 + difference - 1) / difference,
                                  (tail[0] - s + 5 + difference - 1) / difference);
        const int excess_limit = h * tail[0] + 3 * difference + 2;
        const Integer doubled_denominator = 2 * seed * saturated_denominator;
        const Integer normalized_numerator = s * (m / seed);
        assert(doubled_denominator > normalized_numerator);
        const Integer limiting_deficiency = doubled_denominator - normalized_numerator;
        const Integer hi = (doubled_denominator - 1) / limiting_deficiency;
        const Integer lo = std::max(Integer(tail[tail_count - 2] + 1),
            (sigma - excess_limit + deficiency - 1) / deficiency);
        if (lo > hi) return;
        assert(hi < prime_counts.size());
        const std::uint64_t width = hi - lo + 1;
        stats.integer_positions += width;
        stats.max_width = std::max(stats.max_width, width);
        const int primes_in_window = prime_counts[hi] - prime_counts[lo - 1];
        stats.prime_supports += primes_in_window;
        if (!primes_in_window) return;
        ++stats.support_classes;
        for (int k = 0; k < tail_count - 1; ++k) {
            ratios[k] = &divisor_ratio[prime_counts[tail[k]] - 1];
        }
        for (int i = prime_counts[lo - 1]; i < prime_counts[hi]; ++i) {
            const int q = terminal_primes[i];
            tail.back() = q;
            ratios.back() = &divisor_ratio[i];
            stats.max_exponent = std::max(stats.max_exponent, 1);
            exponent.fill(1);
            const Integer minimum_n = m * q;
            const Unit extra = (Integer(excess_limit + 1) * scale + minimum_n - 1) / minimum_n;
            box((1u << tail_count) - 1, excess_limit, 2 * scale + extra);
        }
    }

    void recurse(int used, int first, Integer m, Integer sigma, Integer saturated_denominator) {
        ++stats.prefixes[used];
        const int end = end_index(first, tail_count - used,
            Integer(2 * seed - 6) * (m / seed), Integer(seed) * saturated_denominator);
        if (used == tail_count - 2) {
            stats.closings += end - first;
            for (int i = first; i < end; ++i) {
                const int p = primes[i];
                tail[used] = p;
                close(m * p, sigma * (p + 1), saturated_denominator * (p - 1));
            }
        } else {
            for (int i = first; i < end; ++i) {
                const int p = primes[i];
                tail[used] = p;
                recurse(used + 1, i + 1, m * p, sigma * (p + 1),
                        saturated_denominator * (p - 1));
            }
        }
    }
};

int main(int argc, char** argv) {
    if (argc != 4) return 2;
    const int seed = std::atoi(argv[1]);
    const int shard = std::atoi(argv[2]);
    const int shards = std::atoi(argv[3]);
    if ((seed != 315 && seed != 1155) || shard < 0 || shard >= shards) return 2;
    Search(seed).run(shard, shards);
}
