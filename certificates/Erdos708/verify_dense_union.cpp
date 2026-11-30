#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <limits>
#include <stdexcept>
#include <vector>

// Check the finite quantile inequalities in DenseCovers.md. All endpoints
// are rounded outwards and all comparisons and reported bounds are integral.
using Integer = std::int64_t;
constexpr int units = 100;
constexpr Integer scale = 1000000000;
constexpr Integer denominator = 24LL * units * units * units * units;

struct Bin {
    std::array<Integer, units> lower{}, upper{};
    int capacity = units;

    Bin(int low, int high) {
        Integer lo = scale * low / units, hi = scale * high / units;
        for (int rank = 0; rank < units; ++rank) {
            if (lo >= scale * high / units) capacity = std::min(capacity, rank);
            lower[rank] = lo;
            upper[rank] = hi;
            lo = lo * 101 / 100;
            hi = (hi * 100 + 100) / 101;
        }
    }
};

Integer lower_bound(int mass, const std::array<Bin, 3>& bins,
                    const std::array<int, 3>& counts) {
    std::vector<Integer> low, high;
    for (int i = 0; i < 3; ++i) {
        low.insert(low.end(), bins[i].lower.begin(), bins[i].lower.begin() + counts[i]);
        high.insert(high.end(), bins[i].upper.begin(), bins[i].upper.begin() + counts[i]);
    }
    std::sort(low.begin(), low.end());
    std::sort(high.begin(), high.end());
    const int size = static_cast<int>(low.size());
    Integer pairs = 0, triples = 0;
    int end = size;
    for (Integer x : low) {
        while (end && x + low[end - 1] > scale) --end;
        pairs += size - end;
    }
    for (Integer x : high) {
        end = size;
        for (Integer y : high) {
            while (end && x + y + high[end - 1] >= scale) --end;
            triples += end;
        }
    }
    // Numerator of s − s²/2 + pairs/(2 units²) + (1−s/4) triples/(6 units³).
    return 24LL * mass * units * units * units - 12LL * mass * mass * units * units
        + 12LL * units * units * pairs + (4 * units - mass) * triples;
}

int main() {
    const std::array<Bin, 3> bins{Bin(0, 33), Bin(33, 50), Bin(50, 100)};
    constexpr Integer precision = 1000000000;
    Integer total = 0;
    for (int mass = 80; mass < 100; ++mass) {
        Integer bound = std::numeric_limits<Integer>::max();
        int cases = 0;
        for (int a = 0; a <= std::min(mass - 2, bins[0].capacity); ++a) {
            for (int b = 0; b <= std::min(mass - 2 - a, bins[1].capacity); ++b) {
                int c = mass - 2 - a - b;
                if (c > bins[2].capacity) continue;
                bound = std::min(bound, lower_bound(mass, bins, {a, b, c}));
                ++cases;
            }
        }
        if (!cases) throw std::runtime_error("empty quantile enumeration");
        // Compare against a set with density α=100/201. The contribution to
        // the deletion fraction is max(0,L(s)−α)/mass, rounded DOWN here.
        Integer diff = std::max<Integer>(0, 201 * bound - 100 * denominator);
        // Divide into integer and residual parts to avoid a 64-bit overflow.
        Integer divisor = 201 * denominator * mass;
        Integer contribution = 0, remainder = diff;
        for (int digit = 0; digit < 9; ++digit) {
            remainder *= 10;
            contribution = 10 * contribution + remainder / divisor;
            remainder %= divisor;
        }
        total += contribution;
        std::cout << mass << ' ' << bound << '/' << denominator << ' ' << cases << '\n';
    }
    std::cout << "deletion_fraction_at_100_over_201_at_least " << total << '/' << precision << '\n';
    if (201 * total <= precision) throw std::runtime_error("the bound did not exceed 1/201");
}
