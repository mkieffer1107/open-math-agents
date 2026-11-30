// Independent scalar orbit enumerator for the order-135 CUDA search.
#include <algorithm>
#include <array>
#include <bitset>
#include <fstream>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <string>
#include <vector>
using Row = std::vector<int>;
using Gap = std::bitset<23>;
using W = unsigned long long;
struct Runner {
    int target, shard, shards, first, end, shape[3];
    W A = 0, CA = 0, B = 0, CB = 0, C = 0, CC = 0, raw = 0, prefix = 0;
    std::array<Row, 3> rows;
    std::ofstream output;
    int d45(int a, int b) {
        int d = std::abs(a - b);
        return std::min(d, 45 - d);
    }
    bool canonical(int j) {
        auto &v = rows[j];
        for (int o : v)
            for (int m = 1; m < 45; ++m) {
                if (m % 3 != 1 || std::gcd(m, 45) != 1)
                    continue;
                Row trial;
                for (int x : v)
                    trial.push_back(((x - o + 45) * m) % 45);
                std::sort(trial.begin(), trial.end());
                if (trial < v)
                    return false;
                if (j)
                    break;
            }
        return true;
    }
    void shifts(int inside) {
        using Bits = std::bitset<45>;
        std::array<Bits, 3> mixed;
        std::array<Bits, 45> vb{}, wc{};
        for (int z = 0; z < 3; ++z)
            for (int a : rows[(z + 1) % 3])
                for (int b : rows[z])
                    mixed[z].set((45 + a - b) % 45);
        int total = 0;
        for (int z = 0; z < 3; ++z)
            total += shape[z] * shape[(z + 1) % 3];
        if (inside + total - int(mixed[0].count() + mixed[1].count() + mixed[2].count()) > target)
            return;
        for (int j = 0; j < 45; ++j)
            for (int h = 0; h < 45; ++h) {
                if (mixed[1][h])
                    vb[j].set((h + j) % 45);
                if (mixed[2][h])
                    wc[j].set((h + j) % 45);
            }
        for (int e = 0; e < 15; ++e)
            for (int f = 0; f < 45; ++f) {
                int s = (f - 2 * e + 45) % 45, t = (89 - e - f) % 45;
                auto cover = mixed[0] | vb[s] | wc[t];
                if (inside + total - int(cover.count()) != target)
                    continue;
                Row marks;
                for (int x : rows[0])
                    marks.push_back(3 * x);
                for (int x : rows[1])
                    marks.push_back(3 * ((x + e) % 45) + 1);
                for (int x : rows[2])
                    marks.push_back(3 * ((x + f) % 45) + 2);
                std::sort(marks.begin(), marks.end());
                std::bitset<68> actual;
                for (int x : marks)
                    for (int y : marks)
                        if (y > x)
                            actual.set(std::min(y - x, 135 + x - y));
                if (66 - int(actual.count()) != target)
                    throw std::runtime_error("wrong host defect");
                if (++raw > 20000)
                    throw std::runtime_error("incomplete: output limit");
                for (int x : marks)
                    output << (x == marks.front() ? "" : " ") << x;
                output << "\n";
            }
    }
    void lower(int j, Gap used, int score) {
        auto &v = rows[j];
        if (int(v.size()) == shape[j]) {
            ++(j == 1 ? B : C);
            if (!canonical(j))
                return;
            ++(j == 1 ? CB : CC);
            if (j == 2) {
                shifts(score);
                return;
            }
            rows[2] = {0};
            lower(2, used, score);
            return;
        }
        int need = shape[j] - v.size();
        for (int x = v.back() + 1; x <= 45 - need; ++x) {
            auto next = used;
            int nextscore = score;
            for (int y : v) {
                int d = d45(x, y);
                nextscore += next[d];
                next.set(d);
            }
            if (nextscore > target)
                continue;
            v.push_back(x);
            lower(j, next, nextscore);
            v.pop_back();
        }
    }
    void largest(int upper, int need) {
        // Descending choice of the largest coordinates gives colex rank order.
        if (need) {
            for (int x = need; x < upper; ++x) {
                rows[0][need] = x;
                largest(x, need - 1);
            }
            return;
        }
        int rank = prefix++;
        if (rank % shards != shard || rank / shards < first || rank / shards >= end)
            return;
        Gap taken;
        int score = 0;
        for (int x : rows[0])
            for (int y : rows[0])
                if (y < x) {
                    int d = d45(x, y);
                    score += taken[d];
                    taken.set(d);
                }
        if (score > target)
            return;
        ++A;
        if (!canonical(0))
            return;
        ++CA;
        rows[1] = {0};
        lower(1, taken, score);
    }
};
int main(int argc, char **argv) try {
    if (argc != 8)
        throw std::runtime_error(
            "usage: puncture_replay defect shape shard shards first tasks out");
    Runner r{};
    r.target = std::stoi(argv[1]);
    std::string p = argv[2];
    if (p != "642" && p != "552" && p != "633" && p != "543")
        throw std::runtime_error("bad shape");
    if (r.target != 1 && r.target != 2)
        throw std::runtime_error("bad defect");
    for (int i = 0; i < 3; ++i)
        r.shape[i] = p[i] - '0';
    r.shard = std::stoi(argv[3]);
    r.shards = std::stoi(argv[4]);
    r.first = std::stoi(argv[5]);
    r.end = r.first + std::stoi(argv[6]);
    if (r.shard < 0 || r.shard >= r.shards || r.first < 0 || r.end <= r.first)
        throw std::runtime_error("bad bounds");
    r.output.open(argv[7]);
    if (!r.output)
        throw std::runtime_error("open output");
    r.rows[0].resize(r.shape[0]);
    r.largest(45, r.shape[0] - 1);
    r.output.flush();
    if (!r.output)
        throw std::runtime_error("write output");
    std::cout << "defect=" << r.target << " shape=" << p << " A=" << r.A << " canonA=" << r.CA
              << " B=" << r.B << " canonB=" << r.CB << " C=" << r.C << " canonC=" << r.CC
              << " hosts=" << r.raw << "\n";
} catch (const std::exception &e) {
    std::cerr << e.what() << "\n";
    return 2;
}
