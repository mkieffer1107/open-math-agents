// Necessary conditions for a nine-input counterexample in a fixed middle range.
// A row marked open means that these tests alone do not decide that maximum.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <unordered_map>
#include <vector>

using Integers = std::vector<int>;

bool place(const Integers& factors, std::size_t at, std::array<int, 3> caps) {
    if (at == factors.size()) return true;
    const int p = factors[at];
    for (int i = 0; i < 3; ++i) {
        if (caps[i] < p) continue;
        bool repeated = false;
        for (int j = 0; j < i; ++j) repeated |= caps[i] == caps[j];
        if (repeated) continue;
        auto next = caps;
        next[i] /= p;
        if (place(factors, at + 1, next)) return true;
    }
    return false;
}

class MiddleRange {
    static constexpr int limit = 29999;
    const int lo, hi;
    std::vector<Integers> factors;
    std::array<int, 2048> group_cut{};
    int last_group_cut = 0;
    std::unordered_map<int, int> pair_expiry;
    int m = 0;
    std::uint64_t nodes = 0;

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
            const int first = cost[9 - d] + d;
            cofactors.pop_back();
            Integers tokens;
            for (int c : cofactors)
                tokens.insert(tokens.end(), factors[c].begin(), factors[c].end());
            std::sort(tokens.rbegin(), tokens.rend());
            int low = 140, high = 8640;
            auto fits = [&](int maximum) {
                std::array<int, 3> caps{};
                for (int slot = first + 1; slot <= 12; ++slot)
                    caps[slot - first - 1] = maximum / slot;
                return place(tokens, 0, caps);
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
            return place(tokens, 0, {maximum / 10, maximum / 11, maximum / 12});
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

    bool allowed(int a) const {
        if (a <= m / 10) return false;
        for (int p : factors[a]) {
            if (m >= 13310 && p == 11) return false;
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

    static int shared_factor(const Integers& chosen, int target, int omit = 0) {
        int residue = 1;
        for (int a : chosen)
            if (a != target && a != omit)
                residue = static_cast<int>(static_cast<std::int64_t>(residue) * a % target);
        return std::gcd(residue, target);
    }

    bool possible_nine(const Integers& chosen) const {
        std::unordered_map<int, int> incidence;
        for (int a : chosen) {
            int previous = 0;
            for (int p : factors[a]) {
                if (p != previous) ++incidence[p];
                previous = p;
            }
        }
        for (auto [p, count] : incidence) if (p >= 13 && count < 3) return false;
        for (int b : chosen) {
            const int gb = shared_factor(chosen, b);
            if (gb <= m / 12) return false;
            bool split = false;
            for (int x = 1; x <= m / 11; ++x)
                if (gb % x == 0 && gb / x <= m / 12) { split = true; break; }
            if (!split) continue;
            for (int a : chosen) if (a != b) {
                const int ga = shared_factor(chosen, a, b);
                if (ga <= m / 10) return false;
            }
        }
        return true;
    }

    bool admits(const Integers& candidates, Integers& chosen) {
        if (++nodes > 15000) return true;
        if (chosen.size() == 9) return possible_nine(chosen);
        const std::size_t need = 9 - chosen.size();
        for (std::size_t i = 0; i + need <= candidates.size(); ++i) {
            const int a = candidates[i];
            bool upward = true;
            for (int v = 2 * a; v <= m; v += a)
                if (std::find(chosen.begin(), chosen.end(), v) == chosen.end()) upward = false;
            if (!upward) continue;
            Integers next;
            for (std::size_t j = i + 1; j < candidates.size(); ++j)
                if (!packs(a, candidates[j])) next.push_back(candidates[j]);
            if (next.size() + 1 < need) continue;
            chosen.push_back(a);
            if (admits(next, chosen)) return true;
            chosen.pop_back();
        }
        return false;
    }

public:
    MiddleRange(int low, int high) : lo(low), hi(high), factors(high + 1) {
        if (low < 141 || high > limit || high < low) throw std::invalid_argument("Range");
        for (int p = 2; p <= hi; ++p) if (factors[p].empty()) {
            for (int a = p; a <= hi; a += p)
                for (int q = a; q % p == 0; q /= p) factors[a].push_back(p);
        }
        compute_groups();
    }

    void run() {
        std::cout << "maximum\tstatus\tpool\tsearch_nodes\n";
        for (m = lo; m <= hi; ++m) {
            Integers pool;
            nodes = 0;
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
            std::cout << m << '\t' << (open ? "open" : "proved") << '\t'
                      << pool.size() << '\t' << nodes << '\n';
        }
    }
};

int main(int argc, char** argv) {
    if (argc != 3) return 2;
    MiddleRange(std::stoi(argv[1]), std::stoi(argv[2])).run();
}
