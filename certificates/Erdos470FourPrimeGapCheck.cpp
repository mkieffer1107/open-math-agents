#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <string>
#include <vector>

using Natural = __uint128_t;
using Word = std::uint64_t;

struct Template {
    int second;
    int third;
    int excess_offset;
    int residue;
};

constexpr std::array<Template, 4> shapes{{
    {2, 6, -2, 5},
    {6, 10, 2, 1},
    {4, 10, 2, 1},
    {4, 6, 2, 1},
}};

struct Totals {
    Word triplets = 0;
    Word eligible_gaps = 0;
    Word squarefree_candidates = 0;
    Word repeated_candidates = 0;
};

std::vector<bool> prime_interval(Word first, Word last) {
    std::vector<bool> marked(last - first + 1, true);
    std::vector<Word> small_primes;
    for (Word p = 2; p * p <= last; ++p) {
        bool prime = true;
        for (const auto divisor : small_primes) {
            if (divisor * divisor > p) break;
            if (p % divisor == 0) {
                prime = false;
                break;
            }
        }
        if (!prime) continue;
        small_primes.push_back(p);
        for (Word n = std::max(p * p, ((first + p - 1) / p) * p); n <= last; n += p) {
            marked[n - first] = false;
        }
    }
    return marked;
}

void close(Word m, Word p, const Template& shape, Totals& totals) {
    const Word second = p + shape.second;
    const Word third = p + shape.third;
    const Word excess = p + m + shape.excess_offset;
    const Natural s0 = 2 * m - 6;
    if (excess <= s0 || excess >= 2 * p) return;
    ++totals.eligible_gaps;
    const Natural prefix = Natural(m) * p * second * third;
    const Natural sigma = s0 * (p + 1) * (second + 1) * (third + 1);
    assert(sigma < 2 * prefix);
    const Natural deficiency = 2 * prefix - sigma;

    auto eligible = [&](Natural q) {
        return q > third && q % 2 == 1 &&
            (q > excess || (shape.second == 4 && shape.third == 6 && q == p + 10));
    };
    auto report = [&](Natural q, int power) {
        assert(q < Natural(m) * m);
        if (power == 1) ++totals.squarefree_candidates;
        else ++totals.repeated_candidates;
        std::cout << "candidate " << m << ' ' << p << ' ' << second << ' ' << third
                  << ' ' << Word(q) << ' ' << power << ' ' << excess << '\n';
    };
    const Natural target = sigma - excess;
    if (target % deficiency == 0) {
        const Natural q = target / deficiency;
        if (eligible(q)) report(q, 1);
    }

    const Natural q = sigma / deficiency + 1;
    if (!eligible(q)) return;
    Natural term = sigma % deficiency;
    if (term == 0) return;
    const Natural goal = sigma + (q - 1) * excess;
    int exponent = 0;
    while (term < goal && term <= goal / q) {
        term *= q;
        ++exponent;
    }
    if (term == goal && exponent >= 2) report(q, exponent);
}

int main(int argc, char** argv) {
    if (argc != 4) return 2;
    const Word m = std::strtoull(argv[1], nullptr, 10);
    const int shard = std::atoi(argv[2]);
    const int shards = std::atoi(argv[3]);
    if ((m != 315 && m != 1155 && m != 815634435) || shard < 0 || shard >= shards) return 2;
    const Word first = m + 1;
    const Word length = (8 * m - 1) / 6 - m;
    const Word low = first + length * shard / shards;
    const Word high = first + length * (shard + 1) / shards;
    const auto primes = prime_interval(low, high + 9);
    for (std::size_t i = 0; i < shapes.size(); ++i) {
        const auto shape = shapes[i];
        Totals totals;
        const Word start = low + (shape.residue + 12 - low % 12) % 12;
        for (Word p = start; p < high; p += 12) {
            if (primes[p - low] && primes[p + shape.second - low] && primes[p + shape.third - low]) {
                ++totals.triplets;
                close(m, p, shape, totals);
            }
        }
        std::cout << "summary " << m << ' ' << shard << ' ' << shards << ' ' << i << ' '
                  << low << ' ' << high << ' ' << totals.triplets << ' ' << totals.eligible_gaps
                  << ' ' << totals.squarefree_candidates << ' ' << totals.repeated_candidates << '\n';
    }
}
