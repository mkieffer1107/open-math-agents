// Order-135 puncture hosts, by the exact number of repeated unsigned differences.
// Inputs: defect(1|2), row pattern, shard, shards, firstTask, taskCount, output.
// Each output is an affine representative (possible duplicates) of twelve marks.
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdlib>
#include <cuda_runtime.h>
#include <fstream>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <string>
#include <vector>

#include "search_support.hpp"

namespace ramsey_puncture_impl {
using W = unsigned long long;
constexpr W ALL = (1ULL << 45) - 1;
constexpr int CAP = 20000, T = 128;
#define HD __host__ __device__
HD int mod45(int v) {
    return v < 0 ? v + 45 : (v >= 45 ? v - 45 : v);
}
HD W rot(W v, int d) {
    return ((v << d) | (v >> (45 - d))) & ALL;
}
HD int gap(int x, int y) {
    int d = x > y ? x - y : y - x;
    return d > 22 ? 45 - d : d;
}
HD int comb(int n, int r) {
    int v = 1;
    if (n < r)
        return 0;
    for (int i = 1; i <= r; ++i)
        v = v * (n - r + i) / i;
    return v;
}
HD void decode(int rank, int r, unsigned char *x) {
    int upper = 44;
    for (int j = r; j > 0; --j) {
        int l = j - 1, h = upper;
        while (l + 1 < h) {
            int m = (l + h) / 2;
            if (comb(m, j) <= rank)
                l = m;
            else
                h = m;
        }
        x[j - 1] = l + 1;
        rank -= comb(l, j);
        upper = l;
    }
}
struct Row {
    unsigned char a[6];
};
struct Shape {
    int n[3];
    int defect;
};
struct Found {
    unsigned char s[12];
};
enum { AOK, ACAN, BOK, BCAN, COK, CCAN, LOWER, HARD, RAW_EQUAL, NUM };
struct Stats {
    W n[NUM];
};
__device__ bool append(Row &a, int len, int t, unsigned &used, int &score, int cap) {
    for (int i = 0; i < len; ++i) {
        unsigned bit = 1u << gap(a.a[i], t);
        if (used & bit)
            if (++score > cap)
                return false;
        used |= bit;
    }
    a.a[len] = t;
    return true;
}
__device__ bool canonical(const Row &row, int k, bool affine) {
    W mask = 0;
    for (int i = 0; i < k; ++i)
        mask |= 1ULL << row.a[i];
    for (int i = 0; i < k; ++i)
        for (int m = 1; m < 45; m += 3) {
            // Only units preserving mod-3 class labels; independent translations
            // of each row are restored by the relative shifts below.
            if (m % 5 == 0)
                continue;
            W other = 0;
            for (int j = 0; j < k; ++j)
                other |= 1ULL << ((m * mod45(row.a[j] - row.a[i])) % 45);
            W d = mask ^ other;
            if (other & (d & -d))
                return false;
            if (!affine)
                break;
        }
    return true;
}
__device__ W diffset(const Row &x, int nx, const Row &y, int ny) {
    W result = 0;
    for (int i = 0; i < nx; ++i)
        for (int j = 0; j < ny; ++j)
            result |= 1ULL << mod45(x.a[i] - y.a[j]);
    return result;
}
__device__ void shifts(const Shape &p, Row *rows, int inside, W *counts, W *found, Found *out) {
    int a = p.n[0], b = p.n[1], c = p.n[2];
    W u = diffset(rows[1], b, rows[0], a);
    W v = diffset(rows[2], c, rows[1], b);
    W w = diffset(rows[0], a, rows[2], c);
    int raw = a * b + b * c + c * a;
    int intrinsic = inside + raw - __popcll(u) - __popcll(v) - __popcll(w);
    if (intrinsic > p.defect)
        return;
    ++counts[LOWER];
    for (int s = 0; s < 45; ++s) {
        W v1 = rot(v, s), uv = u | v1;
        if (intrinsic + __popcll(u & v1) > p.defect)
            continue;
        for (int t = (44 - s) % 3; t < 45; t += 3) {
            ++counts[HARD];
            if (inside + raw - __popcll(uv | rot(w, t)) != p.defect)
                continue;
            ++counts[RAW_EQUAL];
            int e = ((134 - s - t) % 45) / 3, f = mod45(s + 2 * e);
            // 3*e = -1-s-t (mod 45); taking 0<=e<15 quotients the
            // affine automorphism x -> 46*x (mod 135).
            W slot = atomicAdd(found, 1ULL);
            if (slot < CAP) {
                Found record{};
                int j = 0;
                for (int h = 0; h < a; ++h)
                    record.s[j++] = 3 * rows[0].a[h];
                for (int h = 0; h < b; ++h)
                    record.s[j++] = 3 * mod45(rows[1].a[h] + e) + 1;
                for (int h = 0; h < c; ++h)
                    record.s[j++] = 3 * mod45(rows[2].a[h] + f) + 2;
                out[slot] = record;
            }
        }
    }
}
template <int WHICH, int DEPTH>
__device__ void expand(const Shape &p, Row *rows, unsigned old, int score, int low, W *counts,
                       W *found, Found *out) {
    if (DEPTH == p.n[WHICH]) {
        ++counts[WHICH == 1 ? BOK : COK];
        if (!canonical(rows[WHICH], DEPTH, false))
            return;
        ++counts[WHICH == 1 ? BCAN : CCAN];
        if constexpr (WHICH == 1) {
            rows[2].a[0] = 0;
            expand<2, 1>(p, rows, old, score, 1, counts, found, out);
        } else
            shifts(p, rows, score, counts, found, out);
        return;
    }
    if constexpr (DEPTH < 5) {
        for (int x = low; x <= 45 - (p.n[WHICH] - DEPTH); ++x) {
            unsigned taken = old;
            int nextscore = score;
            if (append(rows[WHICH], DEPTH, x, taken, nextscore, p.defect))
                expand<WHICH, DEPTH + 1>(p, rows, taken, nextscore, x + 1, counts, found, out);
        }
    }
}
__global__ void search(Shape p, int first, int step, int count, Stats *stats, W *found,
                       Found *out) {
    int i = blockIdx.x * blockDim.x + threadIdx.x;
    W local[NUM] = {};
    if (i < count) {
        Row rows[3] = {};
        unsigned char prefix[5];
        int a = p.n[0];
        decode(first + i * step, a - 1, prefix);
        unsigned used = 0;
        int score = 0;
        bool ok = true;
        for (int j = 1; j < a; ++j)
            if (!append(rows[0], j, prefix[j - 1], used, score, p.defect)) {
                ok = false;
                break;
            }
        if (ok) {
            ++local[AOK];
            if (canonical(rows[0], a, true)) {
                ++local[ACAN];
                expand<1, 1>(p, rows, used, score, 1, local, found, out);
            }
        }
    }
    for (int j = 0; j < NUM; ++j) {
        W z = local[j];
        for (int d = 16; d; d /= 2)
            z += __shfl_down_sync(0xffffffff, z, d);
        if (!(threadIdx.x & 31) && z)
            atomicAdd(&stats->n[j], z);
    }
}
using ramsey_detail::cuda_check;
void execute(int defect, int shape, int shard, int shards, int start, int tasks, const char *path,
             RamseyReport &report) {
    if ((defect != 1 && defect != 2) ||
        (shape != 642 && shape != 633 && shape != 552 && shape != 543) ||
        (defect == 1 && shape == 543))
        throw std::runtime_error("unknown search space");
    Shape p{{shape / 100, (shape / 10) % 10, shape % 10}, defect};
    int ranks = comb(44, p.n[0] - 1);
    if (shard < 0 || shards <= shard || shards > ranks || start < 0 || start > ranks || tasks <= 0)
        throw std::runtime_error("rank bounds");
    int size = 1 + (ranks - 1 - shard) / shards,
        end = start + std::min(tasks, std::max(0, size - start));
    ramsey_detail::OutputFile output(path);
    auto &dst = output.stream;
    Stats total{};
    ramsey_detail::DeviceArray<Stats> device_stats;
    ramsey_detail::DeviceArray<W> device_count;
    ramsey_detail::DeviceArray<Found> device_output(CAP);
    Stats *stats = device_stats.get();
    W *found = device_count.get();
    Found *out = device_output.get();
    auto begin = std::chrono::steady_clock::now();
    for (int ix = start; ix < end;) {
        int work = std::min(16384, end - ix);
        Stats batch{};
        for (;;) {
            cuda_check(cudaMemset(stats, 0, sizeof(Stats)));
            cuda_check(cudaMemset(found, 0, sizeof(W)));
            search<<<(work + T - 1) / T, T>>>(p, shard + ix * shards, shards, work, stats, found,
                                              out);
            cuda_check(cudaGetLastError());
            cuda_check(cudaMemcpy(&batch, stats, sizeof(Stats), cudaMemcpyDeviceToHost));
            W got;
            cuda_check(cudaMemcpy(&got, found, sizeof(W), cudaMemcpyDeviceToHost));
            if (got != batch.n[RAW_EQUAL])
                throw std::runtime_error("emission count mismatch");
            if (got <= CAP)
                break;
            if (work == 1)
                throw std::runtime_error("single-prefix overflow");
            work = (work + 1) / 2;
        }
        if (total.n[RAW_EQUAL] + batch.n[RAW_EQUAL] > CAP) {
            throw std::runtime_error("output limit at task " + std::to_string(ix) +
                                     ", subdivide the requested interval");
        }
        if (batch.n[RAW_EQUAL]) {
            std::vector<Found> v(batch.n[RAW_EQUAL]);
            cuda_check(cudaMemcpy(v.data(), out, v.size() * sizeof(Found), cudaMemcpyDeviceToHost));
            for (auto &r : v)
                std::sort(r.s, r.s + 12);
            std::sort(v.begin(), v.end(), [](const auto &a, const auto &b) {
                return std::lexicographical_compare(a.s, a.s + 12, b.s, b.s + 12);
            });
            for (const auto &r : v) {
                bool seen[68] = {};
                int defect = 0;
                for (int a = 0; a < 12; ++a)
                    for (int b = 0; b < a; ++b) {
                        int d = r.s[a] - r.s[b];
                        d = std::min(d, 135 - d);
                        defect += seen[d];
                        seen[d] = true;
                    }
                if (defect != p.defect)
                    throw std::runtime_error("CPU mark-distance verification failed");
                for (int i = 0; i < 12; ++i)
                    dst << (i ? " " : "") << int(r.s[i]);
                dst << "\n";
            }
        }
        for (int j = 0; j < NUM; ++j)
            total.n[j] += batch.n[j];
        ix += work;
    }
    cuda_check(cudaDeviceSynchronize());
    device_output.release();
    device_count.release();
    device_stats.release();
    output.publish();
    report.ranks = end - start;
    for (int j = 0; j < NUM; ++j)
        report.counters[j] = total.n[j];
    report.seconds =
        std::chrono::duration<double>(std::chrono::steady_clock::now() - begin).count();
}
} // namespace ramsey_puncture_impl

extern "C" int ramsey_puncture(int defect, int shape, int shard, int shards, int first, int tasks,
                               const char *path, RamseyReport *report, char *error,
                               size_t error_size) {
    return ramsey_detail::call(path, report, error, error_size, [&](RamseyReport &complete) {
        ramsey_puncture_impl::execute(defect, shape, shard, shards, first, tasks, path, complete);
    });
}

#ifndef RAMSEY_LIBRARY
int main(int argc, char **argv) try {
    if (argc != 8)
        throw std::runtime_error("usage: puncture135 defect shape shard shards first tasks out");
    int defect = std::stoi(argv[1]), shape = std::stoi(argv[2]), shard = std::stoi(argv[3]),
        shards = std::stoi(argv[4]), start = std::stoi(argv[5]), tasks = std::stoi(argv[6]);
    RamseyReport report{};
    char error[512];
    if (ramsey_puncture(defect, shape, shard, shards, start, tasks, argv[7], &report, error,
                        sizeof(error)))
        throw std::runtime_error(error);
    const char *names[] = {"A",      "canonA",    "B",           "canonB", "C",
                           "canonC", "intrinsic", "shift_tests", "hosts"};
    std::cout << "defect=" << defect << " shape=" << shape << " shard=" << shard << "/" << shards
              << " tasks=" << start << ":" << start + report.ranks;
    for (size_t j = 0; j < sizeof(names) / sizeof(*names); ++j)
        std::cout << " " << names[j] << "=" << report.counters[j];
    std::cout << " seconds=" << report.seconds << std::endl;
} catch (const std::exception &e) {
    std::cerr << e.what() << "\n";
    return 2;
}
#endif
