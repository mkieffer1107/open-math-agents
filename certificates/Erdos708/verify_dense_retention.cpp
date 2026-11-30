#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <limits>
#include <stdexcept>
#include <string>
#include <vector>

// The model and bounds certified by this program are in DenseTargetRetention.md.
using Integer = std::int64_t;
using Wide = __int128_t;

constexpr int units = 100;
constexpr int cap = 150;
constexpr int time_units = 1000;
constexpr Integer precision = 1000000;
constexpr Integer exponent_scale = 1000000000;
constexpr Integer source_scale = 24LL * units * units * units * units;

Integer ceil_div(Wide numerator, Wide denominator) {
    return static_cast<Integer>((numerator + denominator - 1) / denominator);
}

struct Bin {
    std::vector<Integer> lower, upper;

    Bin(int left, int right) {
        Integer lo = exponent_scale * left / 100;
        Integer hi = exponent_scale * right / 100;
        for (int rank = 0; rank < cap && lo < exponent_scale * right / 100; ++rank) {
            lower.push_back(lo);
            upper.push_back(std::max(hi, exponent_scale * left / 100));
            lo = lo * 101 / 100;
            hi = ceil_div(Wide(hi) * 100, 101);
        }
    }
};

// Prefix counts include ordered draws, including repetitions. The source
// bound treats repeat corrections analytically through its diagonal term.
class Draws {
    int ny, nz;
    std::vector<int> counts;

    int index(int i, int j, int k) const { return (i * ny + j) * nz + k; }

public:
    Draws(const std::vector<Integer>& a, const std::vector<Integer>& b,
          const std::vector<Integer>& c, bool less)
        : ny(static_cast<int>(b.size()) + 1), nz(static_cast<int>(c.size()) + 1),
          counts((a.size() + 1) * ny * nz, 0) {
        for (int i = 1; i <= static_cast<int>(a.size()); ++i) {
            for (int j = 1; j < ny; ++j) {
                for (int k = 1; k < nz; ++k) {
                    Integer total = a[i - 1] + b[j - 1] + c[k - 1];
                    int admitted = less ? total < exponent_scale : total > exponent_scale;
                    counts[index(i, j, k)] = admitted
                        + get(i - 1, j, k) + get(i, j - 1, k) + get(i, j, k - 1)
                        - get(i - 1, j - 1, k) - get(i - 1, j, k - 1) - get(i, j - 1, k - 1)
                        + get(i - 1, j - 1, k - 1);
                }
            }
        }
    }

    int get(int i, int j, int k) const { return counts[index(i, j, k)]; }
};

Integer source_base(int mass) {
    return 24LL * mass * units * units * units - 12LL * mass * mass * units * units;
}

Integer diagonal_cap(int mass) {
    constexpr std::array<int, 16> primes{2, 3, 5, 7, 11, 13, 17, 19,
                                         23, 29, 31, 37, 41, 43, 47, 53};
    Integer left = precision * mass / units;
    Wide squares = 0;
    for (int p : primes) {
        Integer entry = std::min(left, ceil_div(precision, p));
        squares += Wide(entry) * entry;
        left -= entry;
    }
    if (left) throw std::runtime_error("increase the list of diagonal caps");
    return ceil_div(squares, precision);
}

struct Cell {
    int mass_upper, small_lower, small_upper;
    Integer base, diag_upper, cross_gain;
};

// An upper bound, in mass units, for the reciprocal mass that can lie between
// the conditional sieve cutoff and the upper endpoint of the smallest bin.
int conditional_gap(Integer exponent_upper) {
    constexpr Integer exp_scale = 1000000000000;
    Integer twice_cutoff = exponent_scale - exponent_upper - 2 * exponent_scale / 1000;
    if (twice_cutoff <= 0) return cap + 1;
    Integer twice_small_upper = 2 * exponent_scale * 33 / 100;
    for (int gap = 0; gap <= cap; ++gap) {
        Integer term = exp_scale, exp_lower = term;
        for (int order = 1; order <= 16; ++order) {
            term = term * gap / (units * order);
            exp_lower += term;
        }
        if (Wide(exp_lower) * twice_cutoff >= Wide(exp_scale) * twice_small_upper) return gap;
    }
    return cap + 1;
}

std::vector<std::vector<Integer>> cross_gains(const Bin& bin) {
    std::vector<int> gaps;
    for (Integer upper : bin.upper) gaps.push_back(conditional_gap(upper));
    std::vector<std::vector<Integer>> gains(cap + 1, std::vector<Integer>(gaps.size() + 1));
    for (int small_mass = 0; small_mass <= cap; ++small_mass) {
        for (std::size_t rank = 0; rank < gaps.size(); ++rank) {
            Integer common = std::clamp(small_mass - gaps[rank], 0, units);
            gains[small_mass][rank + 1] = gains[small_mass][rank] + common * (2 * units - common);
        }
    }
    return gains;
}

class Certificate {
    std::vector<Cell> cells;
    Integer cap_source = std::numeric_limits<Integer>::max();

public:
    Certificate() {
        Bin small(0, 33), middle(33, 50), large(50, 100);
        const std::vector<Integer> zero{0};
        Draws mm(middle.lower, middle.lower, zero, false);
        Draws ml(middle.lower, large.lower, zero, false);
        Draws ll(large.lower, large.lower, zero, false);
        Draws ssm(small.upper, small.upper, middle.upper, true);
        Draws ssl(small.upper, small.upper, large.upper, true);
        Draws smm(small.upper, middle.upper, middle.upper, true);
        Draws sml(small.upper, middle.upper, large.upper, true);
        Draws mmm(middle.upper, middle.upper, middle.upper, true);
        auto middle_gain = cross_gains(middle), large_gain = cross_gains(large);
        for (int a = 0; a <= static_cast<int>(small.upper.size()); ++a) {
            for (int b = 0; b <= static_cast<int>(middle.upper.size()); ++b) {
                for (int c = 0; c <= static_cast<int>(large.upper.size()); ++c) {
                    int mass_lower = a + b + c;
                    if (mass_lower > cap) continue;
                    int mass_upper = std::min(cap, mass_lower + 3);
                    Integer pairs = mm.get(b, b, 1) + 2LL * ml.get(b, c, 1) + ll.get(c, c, 1);
                    Integer triples = a * a * a + 3LL * (ssm.get(a, a, b) + ssl.get(a, a, c)
                        + smm.get(a, b, b)) + 6LL * sml.get(a, b, c) + mmm.get(b, b, b);
                    Integer base = std::min(source_base(mass_lower), source_base(mass_upper))
                        + 12LL * units * units * pairs + (4 * units - mass_upper) * triples;
                    Integer cross = (middle_gain[a][b] + large_gain[a][c]) * precision
                        / (2LL * units * units * units);
                    cells.push_back({mass_upper, a, a + 1, base, diagonal_cap(a + 1), cross});
                    if (mass_lower == cap - 2) {
                        cap_source = std::min<Integer>(cap_source, source_base(cap)
                            + 12LL * units * units * pairs + (4 * units - cap) * triples);
                    }
                }
            }
        }
        if (cap_source == std::numeric_limits<Integer>::max()) {
            throw std::runtime_error("empty cap enumeration");
        }
    }

    Integer lower_deletion(Integer density) const {
        Integer integral = 0;
        for (int tick = 1; tick <= time_units; ++tick) {
            std::array<Integer, cap + 1> allowed{};
            for (int mass = 0; mass <= cap; ++mass) {
                Wide rhs = Wide(density) * time_units * units + Wide(tick) * mass * precision;
                allowed[mass] = ceil_div(source_scale * rhs, Wide(precision) * time_units * units);
            }
            if (allowed[cap] >= cap_source) break;
            Integer avoid = precision;
            for (const Cell& cell : cells) {
                Integer slack = allowed[cell.mass_upper] - cell.base;
                if (slack < 0) continue;
                if (precision * (units - cell.mass_upper) / units + cell.cross_gain >= avoid) {
                    continue;
                }
                Integer difference = 2 * units - cell.mass_upper;
                Integer diag = std::min(cell.diag_upper,
                    ceil_div(Wide(slack) * 8 * units * units * precision,
                             Wide(source_scale) * difference * difference));
                Integer pair_gain = std::max<Integer>(0,
                    precision * cell.small_lower * cell.small_lower / (units * units) - diag);
                Integer discarded = precision * (units - cell.mass_upper) / units
                    + pair_gain * (3 * units - cell.small_upper) / (6 * units) + cell.cross_gain;
                avoid = std::min(avoid, std::max<Integer>(0, discarded));
                if (!avoid) break;
            }
            integral += avoid;
        }
        return integral;
    }
};

int main(int argc, char** argv) {
    if (argc < 3 || argc > 4) {
        std::cerr << "Usage: verify_dense_retention low high [step], density in millionths\n";
        return 2;
    }
    Integer low = std::stoll(argv[1]);
    Integer high = std::stoll(argv[2]);
    Integer step = argc == 4 ? std::stoll(argv[3]) : high - low;
    if (low < 0 || high <= low || high > precision / 2 || step <= 0) return 2;
    Certificate certificate;
    bool passes = true;
    for (Integer a = low; a < high; a += step) {
        Integer b = std::min(high, a + step);
        Integer deletion = certificate.lower_deletion(b);
        Integer required = (precision - 2 * a) * time_units;
        passes = passes && deletion > required;
        std::cout << a << ' ' << b << ' ' << deletion << ' ' << required << '\n';
    }
    return passes ? 0 : 1;
}
