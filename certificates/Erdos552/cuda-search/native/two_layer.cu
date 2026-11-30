// Independent internal sum colors in two 67-vertex layers. Enumerate hosts
// with pairwise disjoint two-step labels; every emitted graph is C4-free.
#include "search_support.hpp"
#include <algorithm>
#include <chrono>
#include <cuda_runtime.h>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>

namespace ramsey_layers_impl {
using W = unsigned long long;
constexpr int P = 67, CAP = 20000, THREADS = 128;
#define HD __host__ __device__
struct Bits {
    W lo, hi;
    HD void put(int x) { (x < 64 ? lo : hi) |= 1ULL << (x & 63); }
    HD bool any() const { return lo || hi; }
    HD int pop() {
#ifdef __CUDA_ARCH__
        int n = lo ? __ffsll(lo) - 1 : 64 + __ffsll(hi) - 1;
#else
        int n = lo ? __builtin_ctzll(lo) : 64 + __builtin_ctzll(hi);
#endif
        auto &t = lo ? lo : hi;
        t &= t - 1;
        return n;
    }
};
HD Bits join(Bits x, Bits y) {
    return {x.lo | y.lo, x.hi | y.hi};
}
HD Bits intersect(Bits x, Bits y) {
    return {x.lo & y.lo, x.hi & y.hi};
}
HD Bits inverse(Bits x) {
    return {~x.lo, (~x.hi) & 7ULL};
}
HD Bits rotate(Bits x, int k) {
    if (k == 0 || k == P)
        return x;
    Bits l{}, r{};
    if (k < 64)
        l = {x.lo << k, ((x.hi << k) | (x.lo >> (64 - k))) & 7};
    else
        l.hi = (x.lo << (k - 64)) & 7;
    int j = P - k;
    if (j < 64)
        r = {(x.lo >> j) | (x.hi << (64 - j)), x.hi >> j};
    else
        r.lo = x.hi >> (j - 64);
    return join(l, r);
}
HD bool before(Bits x, Bits y) {
    W d = x.lo ^ y.lo;
    if (d)
        return x.lo & (d & -d);
    d = x.hi ^ y.hi;
    return x.hi & (d & -d);
}
HD int md(int x) {
    return x < 0 ? x + 67 : x >= 67 ? x - 67 : x;
}
HD int gap(int a, int b) {
    int d = a > b ? a - b : b - a;
    return d > 33 ? 67 - d : d;
}
HD int choose(int n, int r) {
    if (n < r)
        return 0;
    W a = 1;
    for (int i = 1; i <= r; ++i)
        a = a * (n - r + i) / i;
    return int(a);
}
// Fixed field arithmetic is read-only even when multiple callers use one GPU.
struct FieldTable {
    unsigned char value[P][P]{};
};
HD constexpr FieldTable multiplication_by_inverse() {
    FieldTable table{};
    for (int i = 1; i < P; ++i)
        for (int j = 0; j < P; ++j)
            table.value[i][i * j % P] = j;
    return table;
}
__device__ __constant__ FieldTable mult = multiplication_by_inverse();
struct Row {
    unsigned char a[7];
};
enum { S_B, C_B, S_C, C_C, S_A, C_A, ZERO, ONE, TWO, MORE, NUM };
struct Stats {
    W n[NUM];
};
struct Seed {
    unsigned char a[7], b[7], c[7];
};
__device__ bool canonical(const Row &row, int n, Bits verts, bool affine) {
    for (int i = 0; i < n; ++i) {
        if (!affine) {
            if (before(rotate(verts, 67 - row.a[i]), verts))
                return false;
            continue;
        }
        for (int j = 0; j < n; ++j)
            if (j != i) {
                int d = md(row.a[j] - row.a[i]);
                Bits trans{};
                for (int h = 0; h < n; ++h)
                    trans.put(mult.value[d][md(row.a[h] - row.a[i])]);
                if (before(trans, verts))
                    return false;
            }
    }
    return true;
}
__device__ void finish(const Row &a, int na, const Row &b, int nb, const Row &c, int nc,
                       Bits colorsB, W *counts, W *slots, Seed *out) {
    Bits sums{};
    for (int i = 0; i < na; ++i)
        for (int j = 0; j < nc; ++j)
            sums.put(md(a.a[i] + c.a[j]));
    // A+C+t must avoid B+B including diagonal pairs. Each forbidden offset
    // equals one element of B+B minus a value in A+C.
    Bits once{}, twice{}, three{};
    while (sums.any()) {
        Bits translated = rotate(colorsB, 67 - sums.pop());
        three = join(three, intersect(twice, translated));
        twice = join(twice, intersect(once, translated));
        once = join(once, translated);
    }
    Bits good = inverse(once), one = intersect(once, inverse(twice)),
         two = intersect(twice, inverse(three));
    counts[ONE] += __popcll(one.lo) + __popcll(one.hi);
    counts[TWO] += __popcll(two.lo) + __popcll(two.hi);
    counts[MORE] += __popcll(three.lo) + __popcll(three.hi);
    while (good.any()) {
        int t = good.pop();
        ++counts[ZERO];
        W n = atomicAdd(slots, 1ULL);
        if (n < CAP) {
            Seed s{};
            for (int x = 0; x < na; ++x)
                s.a[x] = a.a[x];
            for (int x = 0; x < nb; ++x)
                s.b[x] = b.a[x];
            for (int x = 0; x < nc; ++x)
                s.c[x] = md(c.a[x] + t);
            out[n] = s;
        }
    }
}
template <bool SIDE_C, int D>
__device__ void walk(Row &a, int na, const Row &b, int nb, Row &c, int nc, Bits nbhd, Bits choices,
                     W gaps, Bits vertices, Bits colorsB, W *counts, W *slots, Seed *out) {
    int len = SIDE_C ? nc : na;
    Row &row = SIDE_C ? c : a;
    if (D == len) {
        ++counts[SIDE_C ? S_C : S_A];
        if (!canonical(row, len, vertices, false))
            return;
        ++counts[SIDE_C ? C_C : C_A];
        if constexpr (SIDE_C) {
            a.a[0] = 0;
            walk<false, 1>(a, na, b, nb, c, nc, nbhd, nbhd, 0, {1, 0}, colorsB, counts, slots, out);
        } else
            finish(a, na, b, nb, c, nc, colorsB, counts, slots, out);
        return;
    }
    if constexpr (D < 7) {
        while (choices.any()) {
            int x = choices.pop();
            W used = gaps;
            bool ok = true;
            for (int i = 0; i < D; ++i) {
                W bit = 1ULL << gap(x, row.a[i]);
                if (used & bit) {
                    ok = false;
                    break;
                }
                used |= bit;
            }
            if (ok) {
                row.a[D] = x;
                Bits newv = vertices;
                newv.put(x);
                walk<SIDE_C, D + 1>(a, na, b, nb, c, nc, nbhd, intersect(choices, rotate(nbhd, x)),
                                    used, newv, colorsB, counts, slots, out);
            }
        }
    }
}
__global__ void search(int nb, int first, int stride, int n, Stats *stats, W *slots, Seed *out) {
    int id = blockIdx.x * blockDim.x + threadIdx.x;
    W counts[NUM] = {};
    if (id < n) {
        Row b{};
        b.a[1] = 1;
        int rank = first + id * stride, upper = 65;
        for (int j = nb - 2; j > 0; --j) {
            int l = j - 1, h = upper;
            while (l + 1 < h) {
                int m = (l + h) / 2;
                if (choose(m, j) <= rank)
                    l = m;
                else
                    h = m;
            }
            b.a[j + 1] = l + 2;
            rank -= choose(l, j);
            upper = l;
        }
        W used = 0;
        Bits forbidden{1, 0}, verts{}, sums{};
        bool ok = true;
        for (int i = 0; i < nb && ok; ++i) {
            verts.put(b.a[i]);
            sums.put(md(2 * b.a[i]));
            for (int j = 0; j < i; ++j) {
                int d = gap(b.a[i], b.a[j]);
                W bit = 1ULL << d;
                if (used & bit) {
                    ok = false;
                    break;
                }
                used |= bit;
                forbidden.put(d);
                forbidden.put(67 - d);
                sums.put(md(b.a[i] + b.a[j]));
            }
        }
        if (ok) {
            ++counts[S_B];
            if (canonical(b, nb, verts, true)) {
                ++counts[C_B];
                Row a{}, c{};
                Bits nbhd = inverse(forbidden);
                walk<true, 1>(a, 11 - nb, b, nb, c, 12 - nb, nbhd, nbhd, 0, {1, 0}, sums, counts,
                              slots, out);
            }
        }
    }
    for (int j = 0; j < NUM; ++j) {
        W x = counts[j];
        for (int off = 16; off; off /= 2)
            x += __shfl_down_sync(0xffffffff, x, off);
        if (!(threadIdx.x & 31) && x)
            atomicAdd(&stats->n[j], x);
    }
}
using ramsey_detail::cuda_check;
void execute(int nb, int s, int ss, int tasks, const char *path, RamseyReport &report) {
    if (nb < 5 || nb > 7 || s < 0 || s >= ss || tasks < 1)
        throw std::runtime_error("invalid arguments");
    int ranks = choose(65, nb - 2);
    if (ss > ranks)
        throw std::runtime_error("too many shards");
    int n = std::min(tasks, 1 + (ranks - 1 - s) / ss);
    ramsey_detail::OutputFile output(path);
    auto &dst = output.stream;
    Stats total{};
    ramsey_detail::DeviceArray<Stats> device_stats;
    ramsey_detail::DeviceArray<W> device_count;
    ramsey_detail::DeviceArray<Seed> device_output(CAP);
    Stats *stats = device_stats.get();
    W *slots = device_count.get();
    Seed *out = device_output.get();
    auto begin = std::chrono::steady_clock::now();
    for (int i = 0; i < n;) {
        int batch = std::min(32768, n - i);
        Stats here{};
        cuda_check(cudaMemset(stats, 0, sizeof(Stats)));
        cuda_check(cudaMemset(slots, 0, sizeof(W)));
        search<<<(batch + THREADS - 1) / THREADS, THREADS>>>(nb, s + i * ss, ss, batch, stats,
                                                             slots, out);
        cuda_check(cudaGetLastError());
        cuda_check(cudaMemcpy(&here, stats, sizeof(Stats), cudaMemcpyDeviceToHost));
        W emitted;
        cuda_check(cudaMemcpy(&emitted, slots, sizeof(W), cudaMemcpyDeviceToHost));
        if (emitted != here.n[ZERO])
            throw std::runtime_error("emission mismatch");
        if (emitted + total.n[ZERO] > CAP)
            throw std::runtime_error("incomplete: output cap; subdivide into strided shards");
        if (emitted) {
            std::vector<Seed> v(emitted);
            cuda_check(cudaMemcpy(v.data(), out, emitted * sizeof(Seed), cudaMemcpyDeviceToHost));
            std::vector<std::vector<int>> rows;
            rows.reserve(emitted);
            for (auto &r : v) {
                std::sort(r.c, r.c + 12 - nb);
                std::vector<int> line;
                for (int j = 0; j < 11 - nb; ++j)
                    line.push_back(r.a[j]);
                for (int j = 0; j < nb; ++j)
                    line.push_back(r.b[j]);
                for (int j = 0; j < 12 - nb; ++j)
                    line.push_back(r.c[j]);
                rows.push_back(line);
            }
            std::sort(rows.begin(), rows.end());
            for (auto &row : rows) {
                dst << nb;
                for (int x : row)
                    dst << " " << x;
                dst << "\n";
            }
        }
        for (int j = 0; j < NUM; ++j)
            total.n[j] += here.n[j];
        i += batch;
    }
    cuda_check(cudaDeviceSynchronize());
    device_output.release();
    device_count.release();
    device_stats.release();
    output.publish();
    report.ranks = n;
    for (int j = 0; j < NUM; ++j)
        report.counters[j] = total.n[j];
    report.seconds =
        std::chrono::duration<double>(std::chrono::steady_clock::now() - begin).count();
}
} // namespace ramsey_layers_impl

extern "C" int ramsey_layers(int b, int shard, int shards, int tasks, const char *path,
                             RamseyReport *report, char *error, size_t error_size) {
    return ramsey_detail::call(path, report, error, error_size, [&](RamseyReport &complete) {
        ramsey_layers_impl::execute(b, shard, shards, tasks, path, complete);
    });
}

#ifndef RAMSEY_LIBRARY
int main(int argc, char **argv) try {
    if (argc != 6)
        throw std::runtime_error("usage: two_layer b shard shards tasks output");
    int b = std::stoi(argv[1]), s = std::stoi(argv[2]), ss = std::stoi(argv[3]),
        tasks = std::stoi(argv[4]);
    RamseyReport report{};
    char error[512];
    if (ramsey_layers(b, s, ss, tasks, argv[5], &report, error, sizeof(error)))
        throw std::runtime_error(error);
    const char *label[] = {"sidonB", "canonB", "sidonC", "canonC", "sidonA",
                           "canonA", "zero",   "one",    "two",    "more"};
    std::cout << "b=" << b << " shard=" << s << "/" << ss << " ranks=" << report.ranks << "/"
              << ramsey_layers_impl::choose(65, b - 2);
    for (size_t j = 0; j < sizeof(label) / sizeof(*label); ++j)
        std::cout << " " << label[j] << "=" << report.counters[j];
    std::cout << " seconds=" << report.seconds << std::endl;
} catch (const std::exception &e) {
    std::cerr << e.what() << "\n";
    return 2;
}
#endif
