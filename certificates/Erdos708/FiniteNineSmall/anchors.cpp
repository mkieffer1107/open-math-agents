#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <vector>

struct Prime {
    int value;
    int demand;
    std::vector<int> powers;
};

int exponent_of(int a, int p) {
    int exponent = 0;
    while (a % p == 0) {
        ++exponent;
        a /= p;
    }
    return exponent;
}

std::vector<Prime> support(const std::array<int, 9> &inputs, int maximum) {
    std::vector<int> remaining(inputs.begin(), inputs.end());
    std::vector<Prime> primes;
    for (int p = 2; p <= maximum; ++p) {
        int exponent = 0;
        for (int &a : remaining) {
            while (a % p == 0) {
                ++exponent;
                a /= p;
            }
        }
        if (exponent) {
            Prime prime {p, exponent, {}};
            for (int power = p; power <= maximum; power *= p) {
                prime.powers.push_back(power);
            }
            primes.push_back(prime);
        }
    }
    return primes;
}

bool pays(int maximum, const std::vector<Prime> &primes, std::array<int, 3> chosen) {
    int total = std::count_if(chosen.begin(), chosen.end(), [](int d) { return d != 1; });
    for (const auto &p : primes) {
        for (int additional = 0;; ++additional) {
            if (total + additional > 12) {
                return false;
            }
            int amount = 0;
            for (int power : p.powers) {
                int already = 0;
                for (int anchor : chosen) {
                    already += (anchor % power == 0);
                }
                amount += std::max(already, std::min(already + additional, maximum / power));
            }
            if (amount >= p.demand) {
                total += additional;
                break;
            }
        }
    }
    return true;
}

bool anchors(int maximum, const std::array<int, 9> &inputs) {
    const auto primes = support(inputs, maximum);
    std::vector<int> divisors;
    for (int d = 2; d <= maximum; ++d) {
        int remaining = d;
        for (const auto &p : primes) {
            const int exponent = exponent_of(remaining, p.value);
            if (exponent > p.demand) {
                break;
            }
            for (int e = 0; e < exponent; ++e) {
                remaining /= p.value;
            }
        }
        if (remaining == 1) {
            divisors.push_back(d);
        }
    }
    for (int a : divisors) {
        if (pays(maximum, primes, {a, 1, 1})) {
            return true;
        }
        for (int b : divisors) {
            if (b > a || !pays(maximum, primes, {a, b, 1})) {
                continue;
            }
            if (b <= maximum / 2 || pays(maximum, primes, {std::lcm(a, b), 1, 1})) {
                return true;
            }
        }
    }
    for (int a : divisors) {
        for (int b : divisors) {
            if (b > a || b > maximum / 2) {
                continue;
            }
            for (int c : divisors) {
                if (c > b || c > maximum / 3) {
                    continue;
                }
                if (pays(maximum, primes, {a, b, c})) {
                    return true;
                }
            }
        }
    }
    return false;
}

int main() {
    int maximum;
    std::array<int, 9> inputs;
    int checked = 0;
    int unresolved = 0;
    while (std::cin >> maximum) {
        for (int &a : inputs) {
            if (!(std::cin >> a) || a < 2 || a > maximum || maximum > 512) {
                return 2;
            }
        }
        ++checked;
        if (!anchors(maximum, inputs)) {
            ++unresolved;
            std::cout << "Remaining " << maximum;
            for (int a : inputs) {
                std::cout << ' ' << a;
            }
            std::cout << '\n';
        }
    }
    std::cout << "Checked " << checked << " candidates, " << unresolved << " needed residues\n";
}
