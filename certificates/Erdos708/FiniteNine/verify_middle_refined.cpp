// Refine the middle-range sieve on a supplied list of unresolved maxima.
// Give one maximum per line on standard input. An open row is inconclusive.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <set>
#include <stdexcept>
#include <unordered_map>
#include <vector>

using Integers = std::vector<int>;
using Product = unsigned __int128;

template <std::size_t Slots>
bool place(const Integers& factors, std::size_t at, std::array<int, Slots> caps) {
    if (at == factors.size()) return true;
    const int p = factors[at];
    for (std::size_t i = 0; i < caps.size(); ++i) {
        if (caps[i] < p) continue;
        bool repeated = false;
        for (std::size_t j = 0; j < i; ++j) repeated |= caps[i] == caps[j];
        if (repeated) continue;
        auto next = caps;
        next[i] /= p;
        if (place(factors, at + 1, next)) return true;
    }
    return false;
}

class MiddleRange {
    static constexpr int limit = 13309;
    const int lo, hi;
    const std::uint64_t node_limit;
    std::vector<Integers> factors;
    std::array<int, 2048> group_cut{};
    int last_group_cut = 0;
    std::unordered_map<int, int> pair_expiry;
    std::unordered_map<std::uint64_t, bool> triple_cache, quadruple_cache;
    std::array<std::vector<int>, 12> extra_slots;
    int m = 0;
    std::uint64_t nodes = 0;
    std::uint64_t tested_triples = 0, tested_quadruples = 0;
    Product triple_capacity = 0, quadruple_capacity = 0;
    Integers survivor;
    static constexpr std::size_t cache_limit = 1000000;

    static Integers joined(const Integers& a, const Integers& b) {
        Integers joined = a;
        joined.insert(joined.end(), b.begin(), b.end());
        std::sort(joined.rbegin(), joined.rend());
        return joined;
    }

    void compute_groups() {
        const std::array<int, 8> cost{0, 1, 2, 4, 5, 6, 8, 9};
        for (int mask = 1; mask < 2048; ++mask) {
            Integers cofactors;
            for (int c = 1; c <= 11; ++c)
                if (mask & (1 << (c - 1))) cofactors.push_back(c);
            const int d = static_cast<int>(cofactors.size());
            if (d < 3 || d > 9) continue;
            const int earlier = cost[9 - d];
            const int first = earlier + d;
            Integers tokens;
            int total = 1, common = 1;
            for (int c : cofactors) {
                total *= c;
                common = std::lcm(common, c);
                tokens.insert(tokens.end(), factors[c].begin(), factors[c].end());
            }
            std::sort(tokens.rbegin(), tokens.rend());
            struct Credit {
                int repair_cutoff;
                int remainder;
                Integers tokens;
            };
            std::vector<Credit> credits;
            // Every credited prime power comes from one cofactor. The repair
            // threshold is the one in FiniteNinePrime.md.
            for (int q = 1; q <= common; ++q) if (common % q == 0) {
                int quotient = q;
                Integers remainder;
                for (int p : tokens) {
                    if (quotient % p == 0) quotient /= p;
                    else remainder.push_back(p);
                }
                if (quotient != 1) throw std::logic_error("Invalid cofactor credit");
                credits.push_back({earlier ? (earlier + 1) * q : 0, total / q, std::move(remainder)});
            }
            int low = 140, high = 630;
            auto fits = [&](int maximum) {
                std::array<int, 3> caps{};
                int capacity = 1;
                for (int slot = first + 1; slot <= 12; ++slot)
                    capacity *= caps[slot - first - 1] = maximum / slot;
                for (const auto& credit : credits)
                    if (credit.repair_cutoff <= maximum && credit.remainder <= capacity &&
                        place(credit.tokens, 0, caps)) return true;
                return false;
            };
            if (!fits(high)) throw std::logic_error("Group bound missing");
            while (high > low + 1) {
                const int mid = (low + high) / 2;
                if (fits(mid)) high = mid;
                else low = mid;
            }
            group_cut[mask] = high;
            last_group_cut = std::max(last_group_cut, high);
        }
    }

    bool packs(int a, int b) {
        const int product = a * b;
        auto known = pair_expiry.find(product);
        if (known != pair_expiry.end()) return m >= known->second;
        const auto tokens = joined(factors[a], factors[b]);
        auto fits = [&](int maximum) {
            return place(tokens, 0, std::array{maximum / 10, maximum / 11, maximum / 12});
        };
        int low = lo - 1, high = hi + 1;
        if (fits(lo)) high = lo;
        else if (fits(hi)) {
            while (high > low + 1) {
                const int mid = (low + high) / 2;
                if (fits(mid)) high = mid;
                else low = mid;
            }
        }
        pair_expiry.emplace(product, high);
        return m >= high;
    }

    template <std::size_t Size, std::size_t Slots>
    bool packs_many(const std::array<int, Size>& values, std::array<int, Slots> caps,
                   Product capacity, std::unordered_map<std::uint64_t, bool>& cache,
                   std::uint64_t& tested) {
        std::uint64_t product = 1;
        for (int value : values) product *= value;
        if (product > capacity) return false;
        const auto known = cache.find(product);
        if (known != cache.end()) return known->second;
        ++tested;
        Integers tokens;
        const int max_cap = *std::max_element(caps.begin(), caps.end());
        for (int value : values) {
            const auto& primes = factors[value];
            if (!primes.empty() && primes.back() > max_cap) return false;
            tokens.insert(tokens.end(), primes.begin(), primes.end());
        }
        std::sort(tokens.rbegin(), tokens.rend());
        const bool packed = place(tokens, 0, caps);
        if (cache.size() < cache_limit) cache.emplace(product, packed);
        return packed;
    }

    // Cover the other six inputs in eight sites, then place four factors.
    bool packs_three(int a, int b, int c) {
        return packs_many(std::array{a, b, c}, std::array{m / 9, m / 10, m / 11, m / 12},
            triple_capacity, triple_cache, tested_triples);
    }

    // Cover the other five inputs in six sites, then place six factors.
    bool packs_four(int a, int b, int c, int d) {
        return packs_many(std::array{a, b, c, d},
            std::array{m / 7, m / 8, m / 9, m / 10, m / 11, m / 12},
            quadruple_capacity, quadruple_cache, tested_quadruples);
    }

    bool allowed(int a) const {
        if (a <= m / 10) return false;
        for (int p : factors[a]) {
            if (m >= 630 && 12 * p > m) return false;
            if (p < 13) continue;
            if (3 * p > m || 10LL * p * p <= m) return false;
            if (m >= last_group_cut && 12 * p > m) return false;
        }
        return true;
    }

    int permitted_group(int mask, int compulsory) const {
        int possible = 0;
        for (int sub = mask; sub; sub = (sub - 1) & mask)
            if ((sub & compulsory) == compulsory && group_cut[sub] > m) possible |= sub;
        return possible;
    }

    void prune(Integers& pool) {
        bool changed = true;
        while (changed && !pool.empty()) {
            std::vector<bool> available(m + 1);
            Integers incidence(m + 1), exponents(m + 1), masks(m + 1);
            for (int a : pool) {
                available[a] = true;
                int previous = 0;
                for (int p : factors[a]) {
                    ++exponents[p];
                    if (p != previous) {
                        ++incidence[p];
                        if (p >= 13 && 12 * p > m) masks[p] |= 1 << (a / p - 1);
                    }
                    previous = p;
                }
            }
            for (int p = 13; p <= m; ++p) if (masks[p]) {
                const int required = m % p == 0 ? 1 << (m / p - 1) : 0;
                masks[p] = permitted_group(masks[p], required);
            }
            auto impossible = [&](int a) {
                Integers multiples;
                for (int b = a; b <= m; b += a) {
                    if (!available[b]) return true;
                    for (int c : multiples) if (packs(b, c)) return true;
                    multiples.push_back(b);
                }
                if (multiples.back() != m) multiples.push_back(m);
                for (std::size_t i = 0; i < multiples.size(); ++i)
                    for (std::size_t j = i + 1; j < multiples.size(); ++j)
                        for (std::size_t k = j + 1; k < multiples.size(); ++k)
                            if (packs_three(multiples[i], multiples[j], multiples[k])) return true;
                int shared = 1;
                const auto& fs = factors[a];
                for (std::size_t i = 0; i < fs.size();) {
                    const int p = fs[i];
                    std::size_t j = i + 1;
                    while (j < fs.size() && fs[j] == p) ++j;
                    const int e = static_cast<int>(j - i);
                    if (p >= 13 && incidence[p] < 3) return true;
                    if (p >= 13 && 12 * p > m && !(masks[p] & (1 << (a / p - 1))))
                        return true;
                    for (int v = 0; v < std::min(e, exponents[p] - e); ++v) shared *= p;
                    i = j;
                }
                return shared <= m / 12;
            };
            const auto end = std::remove_if(pool.begin(), pool.end(), impossible);
            changed = end != pool.end();
            pool.erase(end, pool.end());
            if (pool.size() < 9 || pool.front() != m) pool.clear();
        }
    }

    int append_cost(int used, int shared) {
        int& cached = extra_slots[used][shared];
        if (cached != 0) return cached;
        std::array<int, 12> caps{};
        int capacity = 1;
        for (int count = 1; used + count <= 12; ++count) {
            const int cap = m / (used + count);
            caps[count - 1] = cap;
            capacity = std::min(shared, capacity * cap);
            if (capacity >= shared && place(factors[shared], 0, caps)) return cached = count;
        }
        return cached = 13;
    }

    // Beginning with any cover certified by g(0), ..., g(7), pay one whole
    // input at a time. A collision leaves only the cumulative GCD to pay.
    bool sequential_cover(const Integers& chosen) {
        static constexpr int full = (1 << 9) - 1;
        static constexpr std::array<int, 10> cost{0, 1, 2, 4, 5, 6, 8, 9, 13, 13};
        std::array<Product, full + 1> product{};
        std::array<int, full + 1> size{}, best{};
        product[0] = 1;
        for (int mask = 1; mask <= full; ++mask) {
            const int index = __builtin_ctz(static_cast<unsigned>(mask));
            const int prior = mask ^ (1 << index);
            product[mask] = product[prior] * chosen[index];
            size[mask] = size[prior] + 1;
            best[mask] = cost[size[mask]];
        }
        for (int mask = 0; mask < full; ++mask) {
            const int used = best[mask];
            if (used >= 12) continue;
            for (int i = 0; i < 9; ++i) {
                const int bit = 1 << i;
                if ((mask & bit) || best[mask | bit] <= used + 1) continue;
                const int a = chosen[i];
                const int shared = std::gcd(a, static_cast<int>(product[mask] % a));
                best[mask | bit] = std::min(best[mask | bit], used + append_cost(used, shared));
            }
            if (best[full] <= 12) return true;
        }
        return false;
    }

    // Sum the guaranteed occupancy of the nested sets of p^e multiples.
    // For each p independently take the highest valuations outside the anchors.
    bool prime_power_cover(const Integers& chosen) const {
        std::unordered_map<int, int> demand;
        for (int a : chosen) for (int p : factors[a]) ++demand[p];
        const auto pays = [&](int first, int second) {
            int total = (first != 1) + (second != 1);
            for (const auto& [prime, need] : demand) {
                int added = 0;
                for (; total + added <= 12; ++added) {
                    int credit = 0;
                    for (int power = prime; power <= m; power *= prime) {
                        const int anchor = (first % power == 0) + (second % power == 0);
                        credit += std::max(anchor, std::min(anchor + added, m / power));
                    }
                    if (credit >= need) break;
                }
                total += added;
                if (total > 12) return false;
            }
            return true;
        };
        if (pays(1, 1)) return true;
        for (std::size_t i = 0; i < chosen.size(); ++i) {
            const int a = chosen[i];
            if (pays(a, 1)) return true;
            for (std::size_t j = 0; j < i; ++j) {
                const int b = chosen[j];
                if (pays(a, b) && (std::min(a, b) <= m / 2 || pays(std::lcm(a, b), 1))) return true;
            }
        }
        return false;
    }

    bool possible_nine(const Integers& chosen) {
        Product all = 1;
        std::unordered_map<int, int> incidence;
        for (int a : chosen) {
            all *= a;
            int previous = 0;
            for (int p : factors[a]) {
                if (p != previous) ++incidence[p];
                previous = p;
            }
        }
        for (auto [p, count] : incidence) if (p >= 13 && count < 3) return false;
        for (int b : chosen) {
            const int gb = std::gcd(static_cast<int>((all / b) % b), b);
            if (gb <= m / 12) return false;
            bool split = false;
            for (int x = 1; x <= m / 11; ++x)
                if (gb % x == 0 && gb / x <= m / 12) { split = true; break; }
            if (!split) continue;
            for (int a : chosen) if (a != b) {
                const int ga = std::gcd(static_cast<int>((all / b / a) % a), a);
                if (ga <= m / 10) return false;
            }
        }
        for (std::size_t i = 0; i < chosen.size(); ++i)
            for (std::size_t j = i + 1; j < chosen.size(); ++j)
                for (std::size_t k = j + 1; k < chosen.size(); ++k)
                    for (std::size_t l = k + 1; l < chosen.size(); ++l)
                        if (packs_four(chosen[i], chosen[j], chosen[k], chosen[l])) return false;
        return !prime_power_cover(chosen) && !sequential_cover(chosen);
    }

    bool compatible(int a, const Integers& chosen) {
        for (std::size_t i = 0; i < chosen.size(); ++i) {
            if (packs(a, chosen[i])) return false;
            for (std::size_t j = 0; j < i; ++j)
                if (packs_three(a, chosen[i], chosen[j])) return false;
        }
        return true;
    }

    // Each live obligation identifies a set that must meet any completion.
    // Branch on its first included member, omitting the earlier alternatives.
    std::vector<std::size_t> branch_options(const Integers& candidates, const Integers& chosen) const {
        using Indices = std::vector<std::size_t>;
        Indices options(candidates.size());
        std::iota(options.begin(), options.end(), 0);
        const auto choose = [&](Indices next) {
            if (next.size() < options.size()) options = std::move(next);
        };
        Integers tested;
        int missing = 0;
        for (int a : chosen) for (int p : factors[a]) {
            if (p < 13 || std::find(tested.begin(), tested.end(), p) != tested.end()) continue;
            tested.push_back(p);
            const int present = std::count_if(chosen.begin(), chosen.end(),
                [&](int b) { return b % p == 0; });
            if (present >= 3) continue;
            if (chosen.size() + 3 - present > 9) return {};
            missing += 3 - present;
            Indices neighbours;
            for (std::size_t i = 0; i < candidates.size(); ++i)
                if (candidates[i] % p == 0) neighbours.push_back(i);
            if (neighbours.size() < static_cast<std::size_t>(3 - present)) return {};
            choose(std::move(neighbours));
        }
        // At most two p≥13 divide any allowed input, even with multiplicity.
        // This follows from p^3≥13^3 for m≤1000, and p>sqrt(m/10) otherwise.
        if (missing > 2 * (9 - static_cast<int>(chosen.size()))) return {};
        Product all = 1;
        for (int a : chosen) all *= a;
        for (int a : chosen) {
            const int shared = std::gcd(a, static_cast<int>((all / a) % a));
            if (shared > m / 12) continue;
            const int residual = a / shared;
            int potential = shared;
            Indices donors;
            for (std::size_t i = 0; i < candidates.size(); ++i) {
                const int b = candidates[i];
                if (std::gcd(residual, b) == 1) continue;
                potential *= std::gcd(a / potential, b);
                donors.push_back(i);
            }
            if (potential <= m / 12) return {};
            choose(std::move(donors));
        }
        return options;
    }

    bool admits(const Integers& candidates, const Integers& chosen) {
        if (++nodes > node_limit) return true;
        if (chosen.size() == 9) {
            if (!possible_nine(chosen)) return false;
            survivor = chosen;
            return true;
        }
        if (chosen.size() + candidates.size() < 9) return false;
        const auto options = branch_options(candidates, chosen);
        std::vector<bool> excluded(candidates.size());
        for (std::size_t i : options) {
            const int a = candidates[i];
            excluded[i] = true;
            Integers selected = chosen;
            for (int v = a; v <= m; v += a) {
                if (std::find(chosen.begin(), chosen.end(), v) != chosen.end()) continue;
                const auto it = std::lower_bound(candidates.begin(), candidates.end(), v, std::greater<int>());
                if (it == candidates.end() || *it != v || (v != a && excluded[it - candidates.begin()]) ||
                    selected.size() == 9 || !compatible(v, selected)) {
                    selected.clear();
                    break;
                }
                selected.push_back(v);
            }
            if (selected.empty()) continue;
            if (selected.size() == 9) {
                if (admits({}, selected)) return true;
                continue;
            }
            Integers next;
            for (std::size_t j = 0; j < candidates.size(); ++j) {
                const int b = candidates[j];
                if (excluded[j] || b % a == 0) continue;
                bool fits = true;
                for (std::size_t k = chosen.size(); k < selected.size() && fits; ++k) {
                    if (packs(b, selected[k])) { fits = false; break; }
                    for (std::size_t l = 0; l < k; ++l)
                        if (packs_three(b, selected[k], selected[l])) { fits = false; break; }
                }
                if (fits) next.push_back(b);
            }
            if (admits(next, selected)) return true;
        }
        return false;
    }

public:
    MiddleRange(int low, int high, std::uint64_t node_budget)
        : lo(low), hi(high), node_limit(node_budget), factors(high + 1) {
        if (low < 141 || high > limit || high < low) throw std::invalid_argument("Range");
        for (int p = 2; p <= hi; ++p) if (factors[p].empty()) {
            for (int a = p; a <= hi; a += p)
                for (int q = a; q % p == 0; q /= p) factors[a].push_back(p);
        }
        compute_groups();
    }

    void run(const std::set<int>& maxima) {
        std::cout << "maximum\tstatus\tpool\tsearch_nodes\ttested_triples\ttested_quadruples\treason\tsurvivor\n";
        for (int maximum : maxima) {
            m = maximum;
            Integers pool;
            nodes = 0;
            tested_triples = tested_quadruples = 0;
            survivor.clear();
            for (auto& memo : extra_slots) memo.assign(m + 1, 0);
            triple_capacity = quadruple_capacity = 1;
            for (int i = 7; i <= 12; ++i) {
                quadruple_capacity *= m / i;
                if (i >= 9) triple_capacity *= m / i;
            }
            triple_cache.clear();
            quadruple_cache.clear();
            if (allowed(m)) {
                pool.push_back(m);
                for (int a = m - 1; a > m / 10; --a)
                    if (allowed(a) && !packs(a, m)) pool.push_back(a);
                prune(pool);
            }
            bool open = false;
            if (!pool.empty()) {
                Integers chosen{m};
                const Integers rest(pool.begin() + 1, pool.end());
                open = admits(rest, chosen);
            }
            const char* reason = open ? (nodes > node_limit ? "node-limit" : "survivor") : "exhausted";
            std::cout << m << '\t' << (open ? "open" : "proved") << '\t'
                      << pool.size() << '\t' << nodes << '\t' << tested_triples << '\t'
                      << tested_quadruples << '\t' << reason << '\t';
            for (int a : survivor) std::cout << a << ',';
            std::cout << std::endl;
        }
    }
};

int main(int argc, char** argv) {
    if (argc > 2) return 2;
    const std::uint64_t budget = argc == 2 ? std::stoull(argv[1]) : 250000;
    std::set<int> maxima;
    int maximum;
    while (std::cin >> maximum) maxima.insert(maximum);
    if (!std::cin.eof() || maxima.empty() || *maxima.begin() <= 180) return 2;
    MiddleRange(*maxima.begin(), *maxima.rbegin(), budget).run(maxima);
}
