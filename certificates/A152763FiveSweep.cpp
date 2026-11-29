// Enumerate the possible exceptions to 5 | D for k=4t+2, 0 <= t < 5^levels.
// Compile with a C++17 compiler and link with -lgmpxx -lgmp.
// Arguments are levels, number of initial levels to shard, and shard number.
#include <gmpxx.h>
#include <array>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <string>
#include <utility>
#include <vector>

using Word = std::uint64_t;
using Wide = unsigned __int128;
constexpr unsigned smallDigits = 27;
constexpr Word modulus = 7450580596923828125ULL;  // 5^27

struct Prefix {
    Word t;
    Word a;  // 16^t modulo 5^27
};

class Sweep {
public:
    explicit Sweep(unsigned count) : levels(count) {
        if (levels >= smallDigits) throw std::invalid_argument("levels must be at most 26");
        powers[0] = 1;
        lifts[0] = 16;
        for (unsigned j = 1; j <= smallDigits; ++j) {
            powers[j] = 5 * powers[j - 1];
            const Word base = lifts[j - 1];
            const Word square = mul(base, base);
            lifts[j] = mul(mul(square, square), base);
        }
        if (powers[smallDigits] != modulus) throw std::logic_error("modulus mismatch");
        mpz_ui_pow_ui(largeModulus.get_mpz_t(), 5, 96);
    }

    void run(unsigned split, Word shard) {
        if (split > levels || split > 8) throw std::invalid_argument("invalid split");
        std::vector<Prefix> nodes{{0, 1}};
        for (unsigned j = 0; j < split; ++j) {
            std::vector<Prefix> next;
            for (const Prefix &node : nodes) {
                children(j, node, [&](const Prefix &child) { next.push_back(child); });
            }
            nodes = std::move(next);
        }
        if (shard >= nodes.size()) throw std::invalid_argument("invalid shard number");
        descend(split, nodes[shard]);
        Word expected = 1;
        for (unsigned j = split; j < levels; ++j) expected *= 3;
        if (leaves != expected) throw std::logic_error("incomplete prefix tree");
        std::cout << "{\"levels\":" << levels << ",\"split\":" << split
                  << ",\"shard\":" << shard << ",\"prefix\":" << nodes[shard].t
                  << ",\"leaves\":" << leaves << ",\"passed_27_digits\":" << passedSmall
                  << ",\"passed_96_digits\":" << passedLarge << ",\"exceptions\":[";
        print(exceptions);
        std::cout << "],\"unresolved\":[";
        print(unresolved);
        std::cout << "]}\n";
    }

private:
    unsigned levels;
    std::array<Word, smallDigits + 1> powers{}, lifts{};
    mpz_class largeModulus;
    Word leaves = 0, passedSmall = 0, passedLarge = 0;
    std::vector<Word> exceptions, unresolved;

    static Word mul(Word x, Word y) { return static_cast<Word>((Wide(x) * y) % modulus); }
    static Word residue(Word a) {
        return static_cast<Word>((Wide(8) * a + modulus - 4) % modulus);
    }

    template <class Function>
    void children(unsigned depth, Prefix node, Function visit) const {
        unsigned accepted = 0;
        for (unsigned digit = 0; digit < 5; ++digit) {
            const Word nextDigit = (residue(node.a) / powers[depth + 1]) % 5;
            if (nextDigit % 2 == 0) {
                ++accepted;
                visit(node);
            }
            if (digit < 4) {
                node.t += powers[depth];
                node.a = mul(node.a, lifts[depth]);
            }
        }
        if (accepted != 3) throw std::logic_error("lifting failed");
    }

    void descend(unsigned depth, Prefix node) {
        if (depth < levels) {
            children(depth, node, [&](const Prefix &child) { descend(depth + 1, child); });
            return;
        }
        ++leaves;
        Word digits = residue(node.a) / powers[depth + 1];
        while (digits) {
            if ((digits % 5) % 2) return;
            digits /= 5;
        }
        ++passedSmall;
        mpz_class a = 16;
        mpz_powm_ui(a.get_mpz_t(), a.get_mpz_t(), node.t, largeModulus.get_mpz_t());
        mpz_class value = (8*a - 4) % largeModulus;
        if (!evenDigits(value)) return;
        ++passedLarge;
        if (node.t <= 10000) {
            mpz_ui_pow_ui(a.get_mpz_t(), 16, node.t);
            if (evenDigits(8*a - 4)) exceptions.push_back(node.t);
            return;
        }
        // Retain every remaining candidate unless an explicit odd digit rules it out.
        for (unsigned length = 192; length <= 6144; length *= 2) {
            mpz_class mod;
            mpz_ui_pow_ui(mod.get_mpz_t(), 5, length);
            mpz_set_ui(a.get_mpz_t(), 16);
            mpz_powm_ui(a.get_mpz_t(), a.get_mpz_t(), node.t, mod.get_mpz_t());
            if (!evenDigits((8*a - 4) % mod)) return;
        }
        unresolved.push_back(node.t);
    }

    static bool evenDigits(mpz_class value) {
        while (value > 0) {
            const unsigned long digit = mpz_tdiv_q_ui(value.get_mpz_t(), value.get_mpz_t(), 5);
            if (digit % 2) return false;
        }
        return true;
    }

    static void print(const std::vector<Word> &xs) {
        for (std::size_t i = 0; i < xs.size(); ++i) {
            if (i) std::cout << ',';
            std::cout << xs[i];
        }
    }
};

int main(int argc, char **argv) {
    static_assert(sizeof(unsigned long) >= sizeof(Word));
    if (argc != 4) return 2;
    Sweep sweep(std::stoul(argv[1]));
    sweep.run(std::stoul(argv[2]), std::stoull(argv[3]));
}
