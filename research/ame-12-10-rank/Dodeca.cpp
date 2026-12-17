// Exact finite certificate for the twelve-bit graph-basis support bound.
// Binary graph as in K. Kitamura, ame-11-10-lean, lean/BinaryGraph.lean.
// Compile with a C++20 compiler. All tests are active even under NDEBUG.
#include <algorithm>
#include <array>
#include <bit>
#include <bitset>
#include <iostream>
#include <map>
#include <stdexcept>
#include <vector>

namespace {
constexpr unsigned n=12, N=1U<<n, M=12+66+220;
using Row=std::bitset<M+1>; // Last bit is the right hand side.
void check(bool ok) {
  if(!ok) throw std::runtime_error("certificate failed");
}
unsigned rotate12(unsigned x, unsigned d) {
  return ((x<<d)|(x>>(n-d))) & (N-1);
}
unsigned graph(unsigned x) {
  return rotate12(x,3)^rotate12(x,5)^rotate12(x,6)^rotate12(x,7)^rotate12(x,9);
}

const std::vector<unsigned> monomials=[] {
  std::vector<unsigned> v;
  for(unsigned deg=1;deg<=3;deg++)
    for(unsigned m=1;m<N;m++) if(std::popcount(m)==int(deg)) v.push_back(m);
  return v;
}();
Row eval(unsigned x) {
  Row r;
  for(unsigned j=0;j<M;j++)
    r.set(j,(x&monomials[j])==monomials[j]);
  return r;
}

void cubics(const std::vector<unsigned>& D) {
  check(monomials.size()==M);
  std::vector<Row> mat;
  for(auto x:D) {
    auto r=eval(x);
    r.set(M);
    mat.push_back(r);
  }
  std::vector<unsigned> pivots,freecols;
  for(unsigned j=0;j<M;j++) {
    unsigned r=pivots.size(), p=r;
    while(p<mat.size() && !mat[p][j]) p++;
    if(p==mat.size()) { freecols.push_back(j); continue; }
    std::swap(mat[p],mat[r]);
    for(unsigned i=0;i<mat.size();i++) if(i!=r && mat[i][j]) mat[i]^=mat[r];
    pivots.push_back(j);
    if(j==11 || j==77) {
      std::cout<<"rank through column "<<j+1<<" = "<<pivots.size()<<"\n";
      check(pivots.size()==j+1);
    }
  }
  for(unsigned i=pivots.size();i<mat.size();i++) check(mat[i].none());
  check(freecols.size()==1 && pivots.size()==297);
  std::cout<<"cubic rank = "<<pivots.size()<<" of "<<M<<"\n";
  for(unsigned c=0;c<=1;c++) {
    Row solution;
    solution.set(freecols[0],c!=0);
    for(unsigned i=0;i<pivots.size();i++)
      solution.set(pivots[i],mat[i][M]^(c && mat[i][freecols[0]]));
    std::bitset<N> values;
    for(unsigned x=0;x<N;x++) values.set(x, (eval(x)&solution).count()%2);
    check(!values[0]);
    for(unsigned x:D) check(values[x]);
    // For every nonzero displacement exhibit at least one mismatched value.
    for(unsigned h=1;h<N;h++) {
      unsigned x=0;
      while(x<N && values[x]==values[x^h]) x++;
      check(x<N);
    }
    std::cout<<"cubic with "<<values.count()<<" ones has no nonzero period\n";
  }
}
} // namespace

int main() {
  std::vector<unsigned> D;
  std::bitset<N> low;
  for(unsigned x=1;x<N;x++) if(std::popcount(x|graph(x))<=6) {
    D.push_back(x); low.set(x);
  }
  check(D.size()==396);
  for(unsigned x:D) {
    bool found=false;
    for(unsigned y:D) {
      if(!low[x^y]) continue;
      for(unsigned z:D) if(low[x^z] && low[y^z] && low[x^y^z]) {
        found=true;
        break;
      }
      if(found) break;
    }
    check(found);
  }
  std::cout<<"all "<<D.size()<<" low indices are covered by three-spaces\n";
  std::array<int,N> spectrum{};
  std::map<int,int> counts;
  std::vector<unsigned> special;
  for(unsigned u=0;u<N;u++) {
    for(unsigned x:D) spectrum[u]+=std::popcount(x&u)%2 ? -1 : 1;
    counts[spectrum[u]]++;
    if(!u) check(spectrum[u]==396);
    else check(spectrum[u]>=-20 && (spectrum[u]<=28 || spectrum[u]==132));
    if(spectrum[u]==132) special.push_back(u);
  }
  for(auto [v,k]:counts) std::cout<<"Walsh "<<v<<" at "<<k<<" labels\n";
  check(special.size()==36);
  for(auto u:special) for(auto v:special) check(spectrum[u^v]>=28);
  std::cout<<"pair bound for Walsh 132 verified\n";
  cubics(D);
  std::cout<<"PASS\n";
}
