#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <string>
#include <vector>

struct Candidate {
    int value;
    int lower;
    int upper;
    int large_count;
    int lone_prime;
    int largest_small;
    std::vector<int> factors;
};

bool fits(const std::vector<int> &factors, std::size_t index, std::array<int, 3> capacities) {
    if (index == factors.size()) {
        return true;
    }
    for (std::size_t bin = 0; bin < capacities.size(); ++bin) {
        const int p = factors[index];
        if (p > capacities[bin] || (bin && capacities[bin] == capacities[bin - 1])) {
            continue;
        }
        auto next = capacities;
        next[bin] /= p;
        if (fits(factors, index + 1, next)) {
            return true;
        }
    }
    return false;
}

bool pair_packs(const Candidate &a, const Candidate &b, std::int64_t m) {
    if (a.large_count + b.large_count >= 4) {
        return false;
    }
    const int r = std::max(a.largest_small, b.largest_small);
    if (1320LL * r * r * a.value * b.value <= m * m * m) {
        return true;
    }
    std::vector<int> combined = a.factors;
    combined.insert(combined.end(), b.factors.begin(), b.factors.end());
    std::sort(combined.rbegin(), combined.rend());
    return fits(combined, 0, {static_cast<int>(m / 10), static_cast<int>(m / 11), static_cast<int>(m / 12)});
}

bool anchor_pool(const Candidate &anchor, const Candidate &top, const std::vector<Candidate> &candidates,
                 const std::vector<int> &which, int m) {
    std::vector<int> active {anchor.value};
    if (anchor.value != top.value) {
        active.push_back(top.value);
    }
    for (const auto &b : candidates) {
        if (b.value != anchor.value && b.value != top.value && b.lower <= m && m <= b.upper &&
            !pair_packs(anchor, b, m) && !pair_packs(top, b, m)) {
            active.push_back(b.value);
        }
    }
    while (active.size() >= 9) {
        std::vector<unsigned char> member(m + 1);
        std::vector<int> support(m + 1);
        for (int a : active) {
            member[a] = 1;
            int previous = 0;
            for (int p : candidates[which[a]].factors) {
                if (p != previous) {
                    ++support[p];
                }
                previous = p;
            }
        }
        auto cannot_use = [&](int a) {
            for (int multiple = 2 * a; multiple <= m; multiple += a) {
                if (!member[multiple]) {
                    return true;
                }
            }
            for (int p : candidates[which[a]].factors) {
                if (p >= 13 && support[p] < 3) {
                    return true;
                }
            }
            return false;
        };
        if (cannot_use(anchor.value) || cannot_use(top.value)) {
            return false;
        }
        const auto count = active.size();
        active.erase(std::remove_if(active.begin(), active.end(), cannot_use), active.end());
        if (count == active.size()) {
            return true;
        }
    }
    return false;
}

int main(int argc, char **argv) {
    if (argc != 3) {
        return 2;
    }
    const int minimum = std::stoi(argv[1]);
    const int maximum = std::stoi(argv[2]);
    if (minimum < 13310 || maximum > 35999 || minimum > maximum) {
        return 2;
    }
    std::vector<int> divisor(maximum + 1);
    for (int p = 2; p <= maximum; ++p) {
        if (divisor[p]) {
            continue;
        }
        for (int a = p; a <= maximum; a += p) {
            if (!divisor[a]) {
                divisor[a] = p;
            }
        }
    }
    std::vector<Candidate> candidates;
    std::vector<int> which(maximum + 1, -1);
    for (int a = 2; a <= maximum; ++a) {
        Candidate candidate {a, std::max(minimum, a), std::min(maximum, 10 * a - 1), 0, 0, 0, {}};
        bool allowed = true;
        for (int remaining = a; remaining > 1;) {
            const int p = divisor[remaining];
            if (p == 11 || p > maximum / 12) {
                allowed = false;
                break;
            }
            remaining /= p;
            candidate.factors.push_back(p);
            if (p >= 13) {
                ++candidate.large_count;
                candidate.lone_prime = p;
                candidate.lower = std::max(candidate.lower, 12 * p);
                candidate.upper = std::min(candidate.upper, 10 * p * p - 1);
            } else {
                candidate.largest_small = p;
            }
        }
        if (allowed && candidate.lower <= candidate.upper && candidate.large_count <= 2) {
            which[a] = static_cast<int>(candidates.size());
            candidates.push_back(candidate);
        }
    }

    std::vector<int> possible_maxima;
    for (int m = minimum; m <= maximum; ++m) {
        if (which[m] >= 0) {
            const auto &candidate = candidates[which[m]];
            if (candidate.lower <= m && m <= candidate.upper) {
                possible_maxima.push_back(m);
            }
        }
    }

    std::uint64_t tested_pairs = 0;
    std::uint64_t checked_exceptions = 0;
    std::uint64_t unresolved = 0;
    for (const auto &a : candidates) {
        if (a.large_count > 1) {
            continue;
        }
        std::vector<int> changes(possible_maxima.size() + 1);
        const int needed = a.large_count ? 2 : 8;
        for (const auto &b : candidates) {
            if (a.value == b.value || (a.lone_prime && b.value % a.lone_prime)) {
                continue;
            }
            const int lower = std::max(a.lower, b.lower);
            const int upper = std::min(a.upper, b.upper);
            if (lower > upper) {
                continue;
            }
            auto start = std::lower_bound(possible_maxima.begin(), possible_maxima.end(), lower);
            if (start == possible_maxima.end() || *start > upper) {
                continue;
            }
            ++tested_pairs;
            if (pair_packs(a, b, *start)) {
                continue;
            }
            int low = *start;
            int stop = upper + 1;
            while (low + 1 < stop) {
                const int middle = (low + stop) / 2;
                if (pair_packs(a, b, middle)) {
                    stop = middle;
                } else {
                    low = middle;
                }
            }
            ++changes[start - possible_maxima.begin()];
            auto end = std::lower_bound(start, possible_maxima.end(), stop);
            --changes[end - possible_maxima.begin()];
        }
        int bad = 0;
        for (std::size_t i = 0; i < possible_maxima.size(); ++i) {
            bad += changes[i];
            if (bad < needed) {
                continue;
            }
            ++checked_exceptions;
            const int m = possible_maxima[i];
            if (m != a.value && pair_packs(a, candidates[which[m]], m)) {
                continue;
            }
            bool possible = true;
            for (int b = 2 * a.value; b <= m; b += a.value) {
                if (which[b] < 0 || candidates[which[b]].lower > m || candidates[which[b]].upper < m ||
                    pair_packs(a, candidates[which[b]], m)) {
                    possible = false;
                    break;
                }
            }
            if (possible && anchor_pool(a, candidates[which[m]], candidates, which, m)) {
                ++unresolved;
                if (unresolved <= 15) {
                    std::cout << "Shape exception at " << m << ": " << a.value << " with " << bad << " partners\n";
                }
            }
        }
    }
    std::cout << minimum << ".." << maximum << ": " << tested_pairs << " pairs, " << checked_exceptions
              << " after counting partners, " << unresolved << " unresolved shape cases\n";
    return unresolved > 0;
}
