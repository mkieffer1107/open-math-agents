#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <vector>

struct Candidate {
    int value;
    int lower;
    int upper;
    int large_count;
    int largest_small;
    std::vector<int> prime_factors;
};

bool fits(const std::vector<int> &factors, std::size_t index, std::array<int, 3> capacities) {
    if (index == factors.size()) {
        return true;
    }
    const int factor = factors[index];
    for (std::size_t bin = 0; bin < capacities.size(); ++bin) {
        if (factor > capacities[bin] || (bin > 0 && capacities[bin] == capacities[bin - 1])) {
            continue;
        }
        auto remaining = capacities;
        remaining[bin] /= factor;
        if (fits(factors, index + 1, remaining)) {
            return true;
        }
    }
    return false;
}

int main() {
    constexpr int min_maximum = 36000;
    constexpr int max_maximum = 64679;
    std::vector<int> smallest_divisor(max_maximum + 1);
    for (int p = 2; p <= max_maximum; ++p) {
        if (smallest_divisor[p]) {
            continue;
        }
        for (int a = p; a <= max_maximum; a += p) {
            if (!smallest_divisor[a]) {
                smallest_divisor[a] = p;
            }
        }
    }

    std::vector<Candidate> candidates;
    for (int a = 2; a <= max_maximum; ++a) {
        Candidate candidate {a, std::max(min_maximum, a), std::min(max_maximum, 10 * a - 1), 0, 0, {}};
        bool excluded = false;
        for (int remaining = a; remaining > 1;) {
            const int factor = smallest_divisor[remaining];
            if (factor == 11 || factor > max_maximum / 12) {
                excluded = true;
                break;
            }
            candidate.prime_factors.push_back(factor);
            remaining /= factor;
            if (factor >= 13) {
                candidate.lower = std::max(candidate.lower, 12 * factor);
                candidate.upper = std::min(candidate.upper, 10 * factor * factor - 1);
                ++candidate.large_count;
            } else {
                candidate.largest_small = factor;
            }
        }
        if (!excluded && candidate.lower <= candidate.upper && candidate.large_count <= 2) {
            candidates.push_back(candidate);
        }
    }

    std::uint64_t checked = 0;
    std::uint64_t exact = 0;
    for (const auto &a : candidates) {
        if (a.large_count > 1) {
            continue;
        }
        for (const auto &b : candidates) {
            if (a.value == b.value || (b.large_count <= 1 && b.value < a.value)) {
                continue;
            }
            const std::int64_t maximum = std::max(a.lower, b.lower);
            if (maximum > std::min(a.upper, b.upper)) {
                continue;
            }
            ++checked;
            const int r = std::max(a.largest_small, b.largest_small);
            if (1320LL * r * r * a.value * b.value <= maximum * maximum * maximum) {
                continue;
            }
            ++exact;
            std::vector<int> factors = a.prime_factors;
            factors.insert(factors.end(), b.prime_factors.begin(), b.prime_factors.end());
            std::sort(factors.rbegin(), factors.rend());
            if (!fits(factors, 0, {static_cast<int>(maximum / 10),
                                  static_cast<int>(maximum / 11),
                                  static_cast<int>(maximum / 12)})) {
                std::cerr << "Unpacked pair " << a.value << ", " << b.value
                          << " at M = " << maximum << '\n';
                return 1;
            }
        }
    }
    std::cout << "Checked " << checked << " pairs, " << exact << " by exact factor assignment\n";
}
