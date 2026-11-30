#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <string>
#include <unordered_map>
#include <unordered_set>
#include <vector>

using Product = unsigned __int128;

struct ProductHash {
    std::size_t operator()(Product n) const {
        const auto lower = static_cast<std::uint64_t>(n);
        const auto upper = static_cast<std::uint64_t>(n >> 64);
        return lower ^ (upper * 0x9e3779b97f4a7c15ULL);
    }
};

bool fit_factors(const std::vector<int> &factors, std::size_t index, std::array<int, 3> capacities) {
    if (index == factors.size()) {
        return true;
    }
    const int factor = factors[index];
    for (std::size_t bin = 0; bin < capacities.size(); ++bin) {
        if (factor > capacities[bin] || (bin > 0 && capacities[bin] == capacities[bin - 1])) {
            continue;
        }
        auto next = capacities;
        next[bin] /= factor;
        if (fit_factors(factors, index + 1, next)) {
            return true;
        }
    }
    return false;
}

int valuation(int a, int p) {
    int exponent = 0;
    while (a % p == 0) {
        ++exponent;
        a /= p;
    }
    return exponent;
}

struct SmallMaximum {
    int maximum;
    const std::vector<int> &primes;
    const std::vector<std::vector<int>> &factors;
    std::vector<std::vector<bool>> incompatible;
    std::vector<bool> selected;
    std::vector<int> inputs;
    std::vector<int> demand;
    std::vector<int> incidence;
    std::vector<int> large_prime_index;
    std::vector<int> active_large_primes;
    std::vector<std::vector<int>> prime_indices;
    std::unordered_set<Product, ProductHash> tested;
    std::array<std::unordered_map<Product, bool, ProductHash>, 13> factorized;
    std::array<Product, 13> power_budget;
    std::uint64_t leaves = 0;
    std::uint64_t factor_checked = 0;
    std::uint64_t leftover = 0;

    bool allowed(int a) const {
        if (a <= maximum / 12) {
            return false;
        }
        for (int p : factors[a]) {
            if (p >= 13 && p > maximum / 3) {
                return false;
            }
        }
        return true;
    }

    bool pair_packs(int a, int b) const {
        std::vector<int> combined = factors[a];
        combined.insert(combined.end(), factors[b].begin(), factors[b].end());
        std::sort(combined.rbegin(), combined.rend());
        return fit_factors(combined, 0, {maximum / 10, maximum / 11, maximum / 12});
    }

    explicit SmallMaximum(int m, const std::vector<int> &ps, const std::vector<std::vector<int>> &fs)
        : maximum(m), primes(ps), factors(fs), incompatible(m + 1, std::vector<bool>(m + 1)),
          selected(m + 1), demand(ps.size()), incidence(ps.size()), large_prime_index(m + 1, -1),
          prime_indices(m + 1) {
        power_budget[0] = 1;
        for (int slots = 1; slots <= 12; ++slots) {
            power_budget[slots] = power_budget[slots - 1] * maximum;
        }
        for (int a = 2; a <= maximum; ++a) {
            for (int p : factors[a]) {
                auto next = std::lower_bound(primes.begin(), primes.end(), p);
                const int index = static_cast<int>(next - primes.begin());
                prime_indices[a].push_back(index);
                // With maximum at most 180, each value has at most one distinct prime at least 13.
                if (p >= 13) {
                    large_prime_index[a] = index;
                }
            }
        }
    }

    void use_input(int a, int delta) {
        int previous = -1;
        for (int i : prime_indices[a]) {
            demand[i] += delta;
            if (i != previous) {
                incidence[i] += delta;
                if (primes[i] >= 13 && delta > 0 && incidence[i] == 1) {
                    active_large_primes.push_back(i);
                } else if (primes[i] >= 13 && delta < 0 && incidence[i] == 0) {
                    // Backtracking removes inputs in reverse order of insertion.
                    active_large_primes.pop_back();
                }
            }
            previous = i;
        }
    }

    bool can_complete_primes(const std::vector<int> &candidates, int open_slots) const {
        int unmet = 0;
        for (int p : active_large_primes) {
            const int needed = 3 - incidence[p];
            if (needed <= 0) {
                continue;
            }
            unmet += needed;
            if (unmet > open_slots) {
                return false;
            }
            int supply = 0;
            for (int a : candidates) {
                if (large_prime_index[a] == p && ++supply >= needed) {
                    break;
                }
            }
            if (supply < needed) {
                return false;
            }
        }
        return true;
    }

    bool factor_cover(Product product, int slots) {
        if (product <= static_cast<Product>(maximum)) {
            return slots > 0 || product == 1;
        }
        if (product > power_budget[slots]) {
            return false;
        }
        auto &cache = factorized[slots];
        auto known = cache.find(product);
        if (known != cache.end()) {
            return known->second;
        }
        for (int d = maximum; d >= 2; --d) {
            if (product % d != 0) {
                continue;
            }
            Product earlier = product / d;
            if (std::gcd(static_cast<int>(earlier % d), d) <= maximum / slots &&
                factor_cover(earlier, slots - 1)) {
                cache.emplace(product, true);
                return true;
            }
        }
        cache.emplace(product, false);
        return false;
    }

    bool anchored(const std::vector<int> &demand, int first, int second, int anchors) const {
        int total = anchors;
        for (std::size_t i = 0; i < primes.size() && primes[i] <= maximum; ++i) {
            if (demand[i] == 0) {
                continue;
            }
            const int p = primes[i];
            int a = valuation(first, p);
            int b = valuation(second, p);
            for (int added = 0;; ++added) {
                if (total + added > 12) {
                    return false;
                }
                int pay = 0;
                for (int power = p, exponent = 1; power <= maximum; power *= p, ++exponent) {
                    const int preselected = (a >= exponent) + (b >= exponent);
                    pay += std::max(preselected, std::min(preselected + added, maximum / power));
                }
                if (pay >= demand[i]) {
                    total += added;
                    break;
                }
            }
        }
        return true;
    }

    bool split_gcd(int divisor, int first_slots, int second_slots) const {
        for (int d = 1; d <= divisor && d <= maximum / first_slots; ++d) {
            if (divisor % d == 0 && divisor / d <= maximum / second_slots) {
                return true;
            }
        }
        return false;
    }

    void check(Product product) {
        for (std::size_t i = 0; i < primes.size(); ++i) {
            if (primes[i] >= 13 && incidence[i] > 0 && incidence[i] < 3) {
                return;
            }
        }
        ++leaves;
        if (!tested.insert(product).second) {
            return;
        }
        if (anchored(demand, 1, 1, 0)) {
            return;
        }
        std::vector<int> gcds;
        for (std::size_t j = 0; j < inputs.size(); ++j) {
            const int a = inputs[j];
            const int gcd = std::gcd(static_cast<int>((product / a) % a), a);
            if (gcd <= maximum / 12) {
                return;
            }
            gcds.push_back(gcd);
            if (anchored(demand, inputs[j], 1, 1)) {
                return;
            }
        }
        for (std::size_t j = 0; j < inputs.size(); ++j) {
            for (std::size_t k = 0; k < inputs.size(); ++k) {
                if (j == k) {
                    continue;
                }
                const int a = inputs[j];
                const int b = inputs[k];
                const int gcd = std::gcd(static_cast<int>((product / (a * b)) % a), a);
                if ((gcd <= maximum / 10 && split_gcd(gcds[k], 11, 12)) ||
                    (gcds[k] <= maximum / 12 && split_gcd(gcd, 10, 11))) {
                    return;
                }
                if (j < k && anchored(demand, a, b, 2) &&
                    (std::min(a, b) <= maximum / 2 || anchored(demand, std::lcm(a, b), 1, 1))) {
                    return;
                }
            }
        }
        ++factor_checked;
        if (factor_cover(product, 12)) {
            return;
        }
        ++leftover;
        std::cout << "Remaining " << maximum;
        for (int a : inputs) {
            std::cout << ' ' << a;
        }
        std::cout << std::endl;
    }

    void enumerate(const std::vector<int> &candidates, Product product) {
        if (inputs.size() == 9) {
            check(product);
            return;
        }
        const std::size_t needed = 9 - inputs.size();
        for (std::size_t i = 0; i + needed <= candidates.size(); ++i) {
            const int a = candidates[i];
            bool upward = true;
            for (int multiple = 2 * a; multiple <= maximum; multiple += a) {
                if (!selected[multiple]) {
                    upward = false;
                    break;
                }
            }
            if (!upward) {
                continue;
            }
            std::vector<int> next;
            for (std::size_t j = i + 1; j < candidates.size(); ++j) {
                if (incompatible[a][candidates[j]]) {
                    next.push_back(candidates[j]);
                }
            }
            if (next.size() + 1 < needed) {
                continue;
            }
            inputs.push_back(a);
            selected[a] = true;
            use_input(a, 1);
            if (can_complete_primes(next, static_cast<int>(needed) - 1)) {
                enumerate(next, product * a);
            }
            use_input(a, -1);
            selected[a] = false;
            inputs.pop_back();
        }
    }

    void run() {
        if (!allowed(maximum)) {
            return;
        }
        std::vector<int> candidates;
        for (int a = maximum - 1; a > maximum / 12; --a) {
            if (allowed(a) && !pair_packs(maximum, a)) {
                candidates.push_back(a);
            }
        }
        if (candidates.size() < 8) {
            return;
        }
        while (true) {
            std::vector<int> available(primes.size());
            auto count_available = [&](int a) {
                int previous = -1;
                for (int i : prime_indices[a]) {
                    if (i != previous) {
                        ++available[i];
                    }
                    previous = i;
                }
            };
            count_available(maximum);
            for (int a : candidates) {
                count_available(a);
            }
            auto needs_more = [&](int a) {
                return std::any_of(prime_indices[a].begin(), prime_indices[a].end(),
                                   [&](int i) { return primes[i] >= 13 && available[i] < 3; });
            };
            if (needs_more(maximum)) {
                return;
            }
            const auto before = candidates.size();
            candidates.erase(std::remove_if(candidates.begin(), candidates.end(), needs_more), candidates.end());
            if (candidates.size() < 8) {
                return;
            }
            if (candidates.size() == before) {
                break;
            }
        }
        for (std::size_t i = 0; i < candidates.size(); ++i) {
            for (std::size_t j = i + 1; j < candidates.size(); ++j) {
                const int a = candidates[i];
                const int b = candidates[j];
                incompatible[a][b] = !pair_packs(a, b);
            }
        }
        inputs.push_back(maximum);
        selected[maximum] = true;
        use_input(maximum, 1);
        enumerate(candidates, maximum);
    }
};

int main(int argc, char **argv) {
    if (argc != 3) {
        return 2;
    }
    const int lo = std::stoi(argv[1]);
    const int hi = std::stoi(argv[2]);
    if (lo < 89 || hi > 180 || lo > hi) {
        return 2;
    }
    std::vector<std::vector<int>> factors(hi + 1);
    std::vector<int> primes;
    for (int a = 2; a <= hi; ++a) {
        int remaining = a;
        for (int p : primes) {
            while (remaining % p == 0) {
                factors[a].push_back(p);
                remaining /= p;
            }
        }
        if (remaining > 1) {
            primes.push_back(remaining);
            factors[a].push_back(remaining);
        }
    }
    std::uint64_t checked = 0;
    std::uint64_t factored = 0;
    std::uint64_t remaining = 0;
    for (int m = lo; m <= hi; ++m) {
        SmallMaximum test(m, primes, factors);
        test.run();
        checked += test.leaves;
        factored += test.factor_checked;
        remaining += test.leftover;
        std::cout << "M = " << m << ", " << test.leaves << " sets, " << test.tested.size()
                  << " products, " << test.leftover << " unresolved" << std::endl;
    }
    std::cout << lo << ".." << hi << ": " << checked << " sets after pruning, "
              << factored << " through factorization, " << remaining << " unresolved\n";
    return remaining > 0;
}
