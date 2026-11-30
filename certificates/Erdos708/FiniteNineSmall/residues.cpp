#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <limits>
#include <string>
#include <vector>

using Word = std::uint64_t;
constexpr std::size_t max_support = 24;
using Valuations = std::array<int, max_support>;

struct Prime {
    int p;
    int demand;
    int cap;
    int modulus;
};

std::vector<Prime> factors_of_inputs(std::vector<int> inputs, int maximum) {
    std::vector<Prime> primes;
    for (int p = 2; p <= maximum; ++p) {
        int demand = 0;
        for (int &a : inputs) {
            while (a % p == 0) {
                ++demand;
                a /= p;
            }
        }
        if (!demand) {
            continue;
        }
        int cap = 0;
        int modulus = 1;
        for (; cap < demand && modulus <= maximum / p; ++cap) {
            modulus *= p;
        }
        primes.push_back(Prime {p, demand, cap, modulus});
    }
    return primes;
}

Word period_of(const std::vector<Prime> &primes) {
    Word period = 1;
    for (const Prime &prime : primes) {
        if (period > std::numeric_limits<Word>::max() / prime.modulus) {
            return 0;
        }
        period *= prime.modulus;
    }
    return period;
}

struct Window {
    int maximum;
    const std::vector<Prime> &primes;
    std::vector<Valuations> valuations;
    std::vector<unsigned char> used;
    Valuations demand {};
    std::vector<int> witness;

    Window(int m, const std::vector<Prime> &ps)
        : maximum(m), primes(ps), valuations(m), used(m) {
        for (std::size_t j = 0; j < primes.size(); ++j) {
            demand[j] = primes[j].demand;
        }
    }

    void load(Word start) {
        for (auto &site : valuations) {
            site.fill(0);
        }
        for (std::size_t j = 0; j < primes.size(); ++j) {
            const Prime &prime = primes[j];
            const int phase = static_cast<int>(start % prime.modulus);
            int offset = (prime.p - phase % prime.p) % prime.p;
            for (; offset < maximum; offset += prime.p) {
                int multiple = (phase + offset) / prime.p;
                int exponent = 1;
                while (exponent < prime.cap && multiple % prime.p == 0) {
                    ++exponent;
                    multiple /= prime.p;
                }
                valuations[offset][j] = exponent;
            }
        }
    }

    bool pay(int offset, Valuations &remaining) const {
        bool finished = true;
        for (std::size_t j = 0; j < primes.size(); ++j) {
            remaining[j] = std::max(0, remaining[j] - valuations[offset][j]);
            finished &= remaining[j] == 0;
        }
        return finished;
    }

    int score(int offset, const Valuations &remaining, int weight_mode) const {
        int result = 0;
        for (std::size_t j = 0; j < primes.size(); ++j) {
            int weight = 1;
            if (weight_mode == 1) {
                weight = primes[j].p;
            } else if (weight_mode == 2) {
                weight = 16 / std::max(1, remaining[j]);
            }
            result += weight * std::min(remaining[j], valuations[offset][j]);
        }
        return result;
    }

    bool greedy(int slots, int left, int weight_mode) {
        Valuations remaining = demand;
        witness.clear();
        std::fill(used.begin(), used.end(), 0);
        for (int i = 0; i < slots; ++i) {
            int best = 0;
            int chosen = -1;
            for (int offset = maximum - 1; offset >= left; --offset) {
                if (!used[offset]) {
                    int value = score(offset, remaining, weight_mode);
                    if (value > best) {
                        chosen = offset;
                        best = value;
                    }
                }
            }
            if (chosen < 0) {
                return false;
            }
            used[chosen] = 1;
            witness.push_back(chosen);
            if (pay(chosen, remaining)) {
                return true;
            }
        }
        return false;
    }

    bool search(const Valuations &remaining, int slots) {
        if (!slots) {
            return false;
        }
        std::size_t selected = 0;
        int fewest = maximum + 1;
        for (std::size_t j = 0; j < primes.size(); ++j) {
            if (!remaining[j]) {
                continue;
            }
            std::array<int, 16> counts {};
            int count = 0;
            for (int offset = 0; offset < maximum; ++offset) {
                if (!used[offset] && valuations[offset][j]) {
                    ++counts[valuations[offset][j]];
                    ++count;
                }
            }
            int paid = 0;
            int left = slots;
            for (int e = primes[j].cap; e > 0; --e) {
                const int take = std::min(counts[e], left);
                paid += e * take;
                left -= take;
            }
            if (paid < remaining[j]) {
                return false;
            }
            if (count < fewest) {
                selected = j;
                fewest = count;
            }
        }

        std::vector<std::pair<int, int>> candidates;
        for (int offset = 0; offset < maximum; ++offset) {
            if (!used[offset] && valuations[offset][selected]) {
                candidates.emplace_back(score(offset, remaining, 1), offset);
            }
        }
        std::sort(candidates.rbegin(), candidates.rend());
        for (const auto &candidate : candidates) {
            const int offset = candidate.second;
            auto next = remaining;
            used[offset] = 1;
            witness.push_back(offset);
            if (pay(offset, next) || search(next, slots - 1)) {
                return true;
            }
            witness.pop_back();
            used[offset] = 0;
        }
        return false;
    }

    bool solve(int slots) {
        if (greedy(slots, maximum / 3, 1) || greedy(slots, 0, 1) ||
            greedy(slots, 0, 0) || greedy(slots, 0, 2)) {
            return true;
        }
        witness.clear();
        std::fill(used.begin(), used.end(), 0);
        return search(demand, slots);
    }

    bool validate(int slots) const {
        if (witness.empty() || witness.size() > static_cast<std::size_t>(slots)) {
            return false;
        }
        Valuations remaining = demand;
        std::vector<bool> seen(maximum);
        for (int offset : witness) {
            if (offset < 0 || offset >= maximum || seen[offset]) {
                return false;
            }
            seen[offset] = true;
            pay(offset, remaining);
        }
        return std::all_of(remaining.begin(), remaining.end(), [](int deficit) { return deficit == 0; });
    }
};

int main(int argc, char **argv) {
    if (argc != 2 && argc != 4) {
        return 2;
    }
    const int maximum = std::stoi(argv[1]);
    if (maximum < 13 || maximum > 88) {
        return 2;
    }
    std::vector<int> inputs(9);
    for (int &a : inputs) {
        if (!(std::cin >> a) || a < 2 || a > maximum) {
            return 2;
        }
    }
    const auto primes = factors_of_inputs(inputs, maximum);
    const Word period = period_of(primes);
    constexpr int slots = 12;
    if (!period || primes.empty() || primes.size() > max_support) {
        return 2;
    }
    if (argc == 2) {
        std::cout << "Period " << period << '\n';
        return 0;
    }
    Word start = std::stoull(argv[2]);
    const Word end = std::min(period, static_cast<Word>(std::stoull(argv[3])));
    Window window(maximum, primes);
    Word checked = 0;
    for (; start < end;) {
        window.load(start);
        if (!window.solve(slots) || !window.validate(slots)) {
            std::cerr << "Unresolved residue " << start << " with period " << period << '\n';
            return 1;
        }
        const int advance = *std::min_element(window.witness.begin(), window.witness.end()) + 1;
        if (end - start <= static_cast<Word>(advance)) {
            start = end;
        } else {
            start += advance;
        }
        ++checked;
    }
    std::cout << "Covered [" << argv[2] << ", " << end << ") in " << checked << " checked windows\n";
}
