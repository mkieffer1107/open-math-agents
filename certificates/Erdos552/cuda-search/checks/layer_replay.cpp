// Scalar enumeration independent of GPU bitsets and ranks.
#include <algorithm>
#include <array>
#include <bitset>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>
using Row = std::vector<int>;
using M = std::bitset<67>;
using W = unsigned long long;
struct Scan {
    int nb, shard, shards, tasks, inv[67]{};
    W rank = 0, selected = 0, B = 0, cB = 0, C = 0, cC = 0, A = 0, cA = 0, count[4]{};
    M gapsB, sumsB;
    Row a, b, c;
    std::ofstream out;
    int gap(int x, int y) {
        int d = std::abs(x - y);
        return std::min(d, 67 - d);
    }
    bool canon(const Row &v, bool affine) {
        for (int o : v)
            for (int p : v)
                if (o != p) {
                    int m = affine ? inv[(p - o + 67) % 67] : 1;
                    Row w;
                    for (int x : v)
                        w.push_back(m * (x - o + 67) % 67);
                    std::sort(w.begin(), w.end());
                    if (w < v)
                        return false;
                    if (!affine)
                        break;
                }
        return true;
    }
    void finish() {
        M ac;
        for (int x : a)
            for (int z : c)
                ac.set((x + z) % 67);
        for (int t = 0; t < 67; ++t) {
            int num = 0;
            for (int d = 0; d < 67 && num < 3; ++d)
                if (ac[d] && sumsB[(d + t) % 67])
                    ++num;
            ++count[num];
            if (!num) {
                if (count[0] > 20000)
                    throw std::runtime_error("output cap; increase shard count");
                Row image;
                for (int z : c)
                    image.push_back((z + t) % 67);
                std::sort(image.begin(), image.end());
                out << nb;
                for (const Row *row : {&a, &b, &image})
                    for (int mark : *row)
                        out << " " << mark;
                out << "\n";
            }
        }
    }
    void small(bool first, M used) {
        Row &row = first ? c : a;
        int n = (first ? 12 : 11) - nb;
        if (int(row.size()) == n) {
            ++(first ? C : A);
            if (!canon(row, false))
                return;
            ++(first ? cC : cA);
            if (first) {
                a = {0};
                small(false, gapsB);
            } else
                finish();
            return;
        }
        int need = n - row.size();
        for (int x = row.back() + 1; x <= 67 - need; ++x) {
            bool ok = true;
            M next = used;
            for (int z : row) {
                int d = gap(x, z);
                if (next[d]) {
                    ok = false;
                    break;
                }
                next.set(d);
            }
            if (ok) {
                row.push_back(x);
                small(first, next);
                row.pop_back();
            }
        }
    }
    void anchor(int upper, int r) {
        if (r) {
            for (int x = r + 1; x < upper; ++x) {
                b[r + 1] = x;
                anchor(x, r - 1);
            }
            return;
        }
        W i = rank++;
        if (i % shards != W(shard) || i / shards >= W(tasks))
            return;
        ++selected;
        gapsB.reset();
        sumsB.reset();
        for (int j : b)
            for (int h : b)
                if (j >= h) {
                    sumsB.set((j + h) % 67);
                    if (j != h) {
                        int d = gap(j, h);
                        if (gapsB[d])
                            return;
                        gapsB.set(d);
                    }
                }
        ++B;
        if (!canon(b, true))
            return;
        ++cB;
        c = {0};
        small(true, gapsB);
    }
};
int main(int argc, char **argv) try {
    if (argc != 6)
        throw std::runtime_error("usage: layer_replay b shard shards tasks output");
    Scan q{};
    q.nb = std::stoi(argv[1]);
    q.shard = std::stoi(argv[2]);
    q.shards = std::stoi(argv[3]);
    q.tasks = std::stoi(argv[4]);
    if (q.nb < 5 || q.nb > 7 || q.shard < 0 || q.shards <= q.shard || q.tasks <= 0)
        throw std::runtime_error("bad args");
    for (int x = 1; x < 67; ++x)
        for (int j = 1; j < 67; ++j)
            if (x * j % 67 == 1)
                q.inv[x] = j;
    q.out.open(argv[5]);
    if (!q.out)
        throw std::runtime_error("open output");
    q.b.resize(q.nb);
    q.b[1] = 1;
    q.anchor(67, q.nb - 2);
    q.out.flush();
    if (!q.out)
        throw std::runtime_error("write output");
    std::cout << "ranks=" << q.selected << "/" << q.rank << " sidonB=" << q.B << " canonB=" << q.cB
              << " sidonC=" << q.C << " canonC=" << q.cC << " sidonA=" << q.A << " canonA=" << q.cA
              << " zero=" << q.count[0] << " one=" << q.count[1] << " two=" << q.count[2]
              << " more=" << q.count[3] << "\n";
} catch (const std::exception &e) {
    std::cerr << e.what() << "\n";
    return 2;
}
