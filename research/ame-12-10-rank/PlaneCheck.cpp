// Verify the finite Fourier rank obstruction described in Plane.md.
// A point (i,j) in F_5^2 is encoded by 5*i+j and a set by a 25-bit mask.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <unordered_map>
#include <utility>

namespace {
using Mask = std::uint32_t;
using Byte = std::uint8_t;
constexpr Mask all = (1u << 25)-1;
constexpr int reps[] = {5, 6, 7, 8, 9, 1};
constexpr int powers[] = {1, 3, 9, 5, 4}; // powers of a primitive fifth root modulo 11
constexpr int inv[] = {0, 1, 6, 4, 3, 9, 2, 8, 7, 5, 10};
Byte fourier[25][25];

int add(int i, int j) { return 5*((i/5+j/5)%5) + (i%5+j%5)%5; }
int dot(int i, int j) { return (i/5*(j/5) + i%5*(j%5))%5; }
int neg(int i) { return 5*((5-i/5)%5) + (5-i%5)%5; }

int pop(Mask& v) {
    int x = std::countr_zero(v);
    v &= v-1;
    return x;
}

Mask translate(Mask s, int j) {
    Mask a = 0;
    while (s) a |= 1u << add(pop(s), j);
    return a;
}

// The canonical translate is the least mask among translates containing zero.
Mask canonical(Mask s) {
    Mask a = all;
    for (Mask t=s; t; ) a = std::min(a, translate(s, neg(pop(t))));
    return a;
}

// Full column rank over F_11 certifies full column rank in characteristic zero.
bool full(Mask rows, Mask cols) {
    int n = std::popcount(cols);
    if (std::popcount(rows)<n) return false;
    if (rows==all || n<2) return true;
    int js[25];
    int j=0;
    while (cols) js[j++] = pop(cols);
    Byte basis[25][25]={};
    int rank=0;
    while (rows) {
        const auto row = fourier[pop(rows)];
        Byte v[25];
        for (int k=0;k<n;k++) v[k]=row[js[k]];
        for (int k=0;k<n;k++) {
            if (!v[k]) continue;
            auto pivot=basis[k];
            if (!pivot[k]) {
                if (++rank==n) return true;
                int f=inv[v[k]];
                for (int l=k;l<n;l++) pivot[l]=f*v[l]%11;
                break;
            }
            int f=11-v[k];
            for (int l=k+1;l<n;l++) v[l]=(v[l]+f*pivot[l])%11;
        }
    }
    return false;
}
} // namespace

int main() {
    for (int i=0;i<25;i++)
        for (int j=0;j<25;j++) fourier[i][j]=powers[dot(i,j)];
    Mask freq[256][6];
    for (auto& row:freq) for (auto& v:row)
        if (!(std::cin>>v) || !v || v>all) return 2;
    for (Mask v:freq[0]) if (v!=all) return 3;
    int worst=0, cases=0, unresolved=0, systems=0;
    std::array<std::unordered_map<Mask,int>,6> cache;

    // Enumerate the nine holes. Use translations to place one hole at zero,
    // then choose eight of the remaining 24 positions by fixed-popcount iteration.
    for (Mask next=(1u<<8)-1;next<1u<<24;) {
        const Mask holes=(next<<1)|1;
        const Mask low=next & -next;
        const Mask hi=next+low;
        next=hi | (((hi^next)>>2)/low);
        if (canonical(holes)!=holes) continue;
        cases++;
        const Mask active=all^holes;
        std::array<std::pair<int,int>,12> steps;
        for (int j=0;j<12;j++) {
            int h=reps[j%6];
            if (j>=6) h=add(h,h);
            steps[j]={std::popcount(active & translate(active,neg(h))),j};
        }
        std::sort(steps.begin(),steps.end());
        int possible=256;
        for (auto step:steps) {
            int j=step.second, d=j%6, h=reps[d];
            if (j>=6) h=add(h,h);
            // Translation of the column set multiplies each row by a unit.
            Mask cols=canonical(active & translate(active,neg(h)));
            auto& seen=cache[d];
            if (!seen.contains(cols)) {
                int count=0;
                for (int i=1;i<256;i++)
                    if (!full(freq[i][d],cols)) count++;
                seen[cols]=count;
                systems++;
            }
            possible=std::min(possible,seen.at(cols));
            if (possible<16) break;
        }
        worst=std::max(worst,possible);
        if (possible>=16) unresolved++;
    }
    std::cout << "Systems " << systems << ", translation classes " << cases
              << ", worst upper bound " << worst << ", unresolved " << unresolved << '\n';
    return cases==81719 && unresolved==0 ? 0 : 1;
}
