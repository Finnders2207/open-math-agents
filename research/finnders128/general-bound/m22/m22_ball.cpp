// Integer sphere enumeration. See M22_EXACT_HALF.md for the rounding proof.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <string>

namespace {
constexpr int rank = 55;
constexpr int order = 77;
constexpr std::int64_t scale = 1 << 20;
using Integer = std::int64_t;
using VertexVector = std::array<int, order>;

std::array<VertexVector, rank> basis;
VertexVector target;
std::array<int, rank> weight, bound, error, coefficient;
std::array<std::array<int, rank>, rank> mu;
std::array<Integer, rank> center;
Integer nodes = 0, leaves = 0, accepted = 0;
int threshold;

void check_leaf() {
    ++leaves;
    Integer norm = 0;
    for (int v = 0; v < order; ++v) {
        Integer value = target[v];
        for (int j = 0; j < rank; ++j) value -= Integer(coefficient[j]) * basis[j][v];
        norm += value * value;
    }
    if (norm <= threshold) ++accepted;
}

void enumerate(int i, Integer budget) {
    if (i < 0) {
        check_leaf();
        return;
    }
    ++nodes;
    // Mathematical floor division for a signed center.
    const int floor_center = int(center[i] / scale) - int(center[i] % scale < 0);
    for (int direction : {-1, 1}) {
        const int start = direction < 0 ? std::min(floor_center, bound[i])
                                        : std::max(floor_center + 1, -bound[i]);
        for (int x = start; x >= -bound[i] && x <= bound[i]; x += direction) {
            const Integer delta = std::max<Integer>(0, std::abs(center[i] - scale * x) - error[i]);
            const Integer charge = (__int128(weight[i]) * delta * delta) / (scale * scale);
            // Moving farther from the center only increases this lower bound.
            if (charge > budget) break;
            coefficient[i] = x;
            for (int j = 0; j < i; ++j) center[j] -= Integer(x) * mu[j][i];
            enumerate(i - 1, budget - charge);
            for (int j = 0; j < i; ++j) center[j] += Integer(x) * mu[j][i];
        }
    }
}
}

int main(int argc, char** argv) {
    if (argc != 2) return 1;
    threshold = std::stoi(argv[1]);
    if (threshold != 436 && threshold != 480 && threshold != 512) return 1;
    int size;
    std::cin >> size;
    if (size != rank) return 1;
    for (int i = 0; i < rank; ++i) {
        std::cin >> weight[i] >> center[i] >> bound[i];
        for (int& entry : mu[i]) std::cin >> entry;
        if (weight[i] <= 0 || bound[i] < 0 || bound[i] > 22) return 1;
    }
    for (auto& row : basis) for (int& x : row) std::cin >> x;
    for (int& x : target) std::cin >> x;
    if (!std::cin) return 1;
    for (int i = 0; i < rank; ++i) {
        error[i] = 1;
        for (int j = i + 1; j < rank; ++j) error[i] += bound[j];
    }
    enumerate(rank - 1, 1024LL * threshold);
    std::cout << "Squared radius " << threshold << ", nodes " << nodes << ", exact leaves "
              << leaves << ", vectors in ball " << accepted << '\n';
    return accepted == (threshold == 512 ? 34600 : 0) ? 0 : 1;
}
