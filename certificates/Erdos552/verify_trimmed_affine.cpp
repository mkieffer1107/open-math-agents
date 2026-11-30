#include <algorithm>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>

// Replay the finite witnesses by constructing every edge and checking every
// unordered pair of neighbors. Vertices are nonzero vectors over a binary field.
int field_product(int a, int b, int size, int polynomial) {
    int result = 0;
    while (b) {
        if (b & 1) result ^= a;
        a <<= 1;
        if (a & size) a ^= polynomial;
        b >>= 1;
    }
    return result;
}

void verify(int size, int polynomial, int shard = 0, int shards = 1) {
    std::vector<std::vector<int>> product(size, std::vector<int>(size));
    std::vector<int> inverse(size);
    for (int a = 1; a < size; ++a) {
        for (int b = 1; b < size; ++b) {
            product[a][b] = field_product(a, b, size, polynomial);
            if (product[a][b] == 1) inverse[a] = b;
        }
        if (!inverse[a]) throw std::runtime_error("polynomial fails the field test");
    }

    const int removed = size;  // vector (1,0)
    std::vector<int> labels(size * size, -1), vertices;
    for (int v = 1; v < size * size; ++v) {
        if (v == removed || (v % size == 1 && v / size >= 4)) continue;
        labels[v] = static_cast<int>(vertices.size());
        vertices.push_back(v);
    }
    const int order = static_cast<int>(vertices.size());
    if (order != size * size - size + 2) throw std::runtime_error("unexpected vertex count");
    std::vector<std::vector<int>> neighbors(order);
    for (int index = 0; index < order; ++index) {
        const int v = vertices[index], a = v / size, b = v % size;
        for (int t = 0; t < size; ++t) {
            // Solving a*d + b*c = 1 gives all adjacent (c,d).
            const int c = a ? t : inverse[b];
            const int d = a ? product[inverse[a]][1 ^ product[b][t]] : t;
            const int endpoint = labels[c * size + d];
            if (endpoint >= 0) neighbors[index].push_back(endpoint);
        }
        auto& row = neighbors[index];
        std::sort(row.begin(), row.end());
        if (std::adjacent_find(row.begin(), row.end()) != row.end() ||
            std::binary_search(row.begin(), row.end(), index)) {
            throw std::runtime_error("a neighbor list contains a loop or duplicate");
        }
    }

    std::vector<std::uint64_t> offset(order);
    std::uint64_t pairs = 0;
    for (int b = shard; b < order; b += shards) {
        offset[b] = pairs;
        pairs += b;
    }
    std::vector<std::uint64_t> seen((pairs + 63) / 64);
    int minimum = order;
    std::uint64_t degree_sum = 0, two_paths = 0;
    for (int v = 0; v < order; ++v) {
        const auto& row = neighbors[v];
        minimum = std::min(minimum, static_cast<int>(row.size()));
        degree_sum += row.size();
        for (std::size_t j = 0; j < row.size(); ++j) {
            const int b = row[j];
            if (!std::binary_search(neighbors[b].begin(), neighbors[b].end(), v)) {
                throw std::runtime_error("asymmetric adjacency");
            }
            if (b % shards != shard) continue;
            for (std::size_t i = 0; i < j; ++i) {
                const std::uint64_t position = offset[b] + row[i];
                const std::uint64_t bit = std::uint64_t(1) << (position % 64);
                auto& word = seen[position / 64];
                if (word & bit) throw std::runtime_error("a pair has two common neighbors");
                word |= bit;
                ++two_paths;
            }
        }
    }
    const int n = (size - 1) * (size - 1) + 2;
    if (minimum < size - 1 || order - 1 - minimum >= n) {
        throw std::runtime_error("complement contains the forbidden star");
    }
    std::cout << "r=" << size << " shard=" << shard << "/" << shards
              << " leaves=" << n << " vertices=" << order
              << " edges=" << degree_sum / 2 << " minimum_degree=" << minimum
              << " checked_neighbor_pairs=" << two_paths << '\n';
}

int main(int argc, char** argv) {
    if (argc != 1 && argc != 2 && argc != 4) return 2;
    const int selected = argc > 1 ? std::stoi(argv[1]) : 0;
    const int shard = argc == 4 ? std::stoi(argv[2]) : 0;
    const int shards = argc == 4 ? std::stoi(argv[3]) : 1;
    if (shards < 1 || shard < 0 || shard >= shards) return 2;
    const int polynomials[] = {0x0b, 0x13, 0x25, 0x43, 0x83, 0x11b};
    bool ran = false;
    for (int i = 0; i < 6; ++i) {
        const int order = 8 << i;
        if (argc > 1 && selected != order) continue;
        verify(order, polynomials[i], shard, shards);
        ran = true;
    }
    return ran ? 0 : 2;
}
