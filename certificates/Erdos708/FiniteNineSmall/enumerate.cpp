#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <limits>
#include <numeric>
#include <string>
#include <unordered_map>
#include <vector>

using Product = std::uint64_t;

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
    std::array<std::unordered_map<Product, bool>, 13> factorized;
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
          selected(m + 1) {
        power_budget[0] = 1;
        for (int slots = 1; slots <= 12; ++slots) {
            const Product previous = power_budget[slots - 1];
            const Product limit = std::numeric_limits<Product>::max();
            power_budget[slots] = previous > limit / maximum ? limit : previous * maximum;
        }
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

    void check() {
        std::vector<int> demand(primes.size());
        std::vector<int> support(primes.size());
        std::vector<std::vector<int>> values;
        for (int a : inputs) {
            values.emplace_back(primes.size());
            for (std::size_t i = 0; i < primes.size() && primes[i] <= a; ++i) {
                const int exponent = valuation(a, primes[i]);
                values.back()[i] = exponent;
                demand[i] += exponent;
                support[i] += (exponent != 0);
            }
        }
        for (std::size_t i = 0; i < primes.size(); ++i) {
            if (primes[i] >= 13 && support[i] > 0 && support[i] < 3) {
                return;
            }
        }
        ++leaves;
        if (anchored(demand, 1, 1, 0)) {
            return;
        }
        std::vector<int> gcds;
        for (std::size_t j = 0; j < inputs.size(); ++j) {
            int gcd = 1;
            for (std::size_t i = 0; i < primes.size(); ++i) {
                for (int k = std::min(values[j][i], demand[i] - values[j][i]); k > 0; --k) {
                    gcd *= primes[i];
                }
            }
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
                int gcd = 1;
                for (std::size_t i = 0; i < primes.size(); ++i) {
                    for (int e = std::min(values[j][i], demand[i] - values[j][i] - values[k][i]); e > 0; --e) {
                        gcd *= primes[i];
                    }
                }
                if ((gcd <= maximum / 10 && split_gcd(gcds[k], 11, 12)) ||
                    (gcds[k] <= maximum / 12 && split_gcd(gcd, 10, 11))) {
                    return;
                }
                const int a = inputs[j];
                const int b = inputs[k];
                if (j < k && anchored(demand, a, b, 2) &&
                    (std::min(a, b) <= maximum / 2 || anchored(demand, std::lcm(a, b), 1, 1))) {
                    return;
                }
            }
        }
        Product product = 1;
        for (int a : inputs) {
            product *= a;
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

    void enumerate(const std::vector<int> &candidates) {
        if (inputs.size() == 9) {
            check();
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
            enumerate(next);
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
        for (std::size_t i = 0; i < candidates.size(); ++i) {
            for (std::size_t j = i + 1; j < candidates.size(); ++j) {
                const int a = candidates[i];
                const int b = candidates[j];
                incompatible[a][b] = !pair_packs(a, b);
            }
        }
        inputs.push_back(maximum);
        selected[maximum] = true;
        enumerate(candidates);
    }
};

int main(int argc, char **argv) {
    if (argc != 3) {
        return 2;
    }
    const int lo = std::stoi(argv[1]);
    const int hi = std::stoi(argv[2]);
    if (lo < 13 || hi > 88 || lo > hi) {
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
    }
    std::cout << lo << ".." << hi << ": " << checked << " sets after pruning, "
              << factored << " through factorization, " << remaining << " unresolved\n";
    return remaining > 0;
}
