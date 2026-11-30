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

BigInt natural(Integer value) {
    const std::uint64_t words[]{static_cast<std::uint64_t>(value),
                                static_cast<std::uint64_t>(value >> 64)};
    BigInt result;
    mpz_import(result.get_mpz_t(), 2, -1, sizeof(words[0]), 0, 0, words);
    return result;
}

class Search {
public:
    explicit Search(int seed) : seed(seed) {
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
                if ((i * int(primes.size()) + j) % shards != shard) continue;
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
                  << ' ' << stats.small_excess << ' ' << stats.max_exponent << '\n';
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
    };
    int seed;
    int cap_index = 0;
    std::vector<int> primes;
    std::vector<int> terminal_primes;
    std::vector<int> prime_counts;
    std::vector<std::array<Products, tail_count + 1>> products;
    std::array<int, tail_count> tail{};
    std::array<int, tail_count> exponent{};
    std::array<BigInt, tail_count> powers{};
    std::array<BigInt, tail_count> factor_sums{};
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

    void box(const BigInt& m, const BigInt& sigma, const BigInt& upper_num,
             const BigInt& upper_den, unsigned free, int limit) {
        ++stats.boxes;
        if (upper_num <= 2 * upper_den) return;
        const BigInt excess = sigma - 2 * m;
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
        assert(free);
        int index = 0;
        while ((free & (1u << index)) == 0) ++index;
        BigInt first_missing = powers[index] * tail[index];
        for (int i = index + 1; i < tail_count; ++i) {
            if ((free & (1u << i)) == 0) continue;
            const BigInt candidate = powers[i] * tail[i];
            if (candidate < first_missing) {
                index = i;
                first_missing = candidate;
            }
        }
        const int p = tail[index];
        const BigInt lower_upper_num = (upper_num / p) * factor_sums[index];
        const BigInt lower_upper_den = (upper_den / (p - 1)) * powers[index];
        box(m, sigma, lower_upper_num, lower_upper_den, free & ~(1u << index), limit);
        const BigInt raised_m = m * p;
        const BigInt raised_sigma = sigma * p + sigma / factor_sums[index];
        ++exponent[index];
        stats.max_exponent = std::max(stats.max_exponent, exponent[index]);
        const BigInt old_power = powers[index];
        const BigInt old_sum = factor_sums[index];
        powers[index] = first_missing;
        factor_sums[index] = old_sum * p + 1;
        box(raised_m, raised_sigma, upper_num, upper_den, free, limit);
        factor_sums[index] = old_sum;
        powers[index] = old_power;
        --exponent[index];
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
        if (primes_in_window) ++stats.support_classes;
        for (int i = prime_counts[lo - 1]; i < prime_counts[hi]; ++i) {
            const int q = terminal_primes[i];
            tail.back() = q;
            stats.max_exponent = std::max(stats.max_exponent, 1);
            for (int k = 0; k < tail_count; ++k) {
                exponent[k] = 1;
                powers[k] = tail[k];
                factor_sums[k] = tail[k] + 1;
            }
            const BigInt low_m = natural(m * q);
            const BigInt low_sigma = natural(sigma * (q + 1));
            const BigInt high_num = natural(normalized_numerator * q);
            const BigInt high_den = natural((doubled_denominator / 2) * (q - 1));
            box(low_m, low_sigma, high_num, high_den, (1u << tail_count) - 1, excess_limit);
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
