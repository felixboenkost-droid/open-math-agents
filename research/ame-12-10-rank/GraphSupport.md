# At least 26 occupied vectors in a particular binary graph basis

This note gives a restriction on a construction of AME(12,10). The proof combines a counting argument and [an exhaustive integer calculation](Dodeca.cpp). It is separate from the [Lean proof of the Schmidt rank bound](AME1210.lean).

## Claim

Let $G$ be the twelve-vertex binary circulant with offsets $3,5,6,7,9$, as in [Kitamura's graph](https://github.com/KitaKen1/ame-11-10-lean/blob/6b7d009a43970587a3386b690221bec4339ce271/lean/BinaryGraph.lean). Write $|g_s\rangle=Z^s|G\rangle$ for its graph basis, indexed by $s\in\mathbb F_2^{12}$. For **any** six-uniform mixed state $\rho$ of twelve qubits, at least 26 of the probabilities $p_s=\langle g_s|\rho|g_s\rangle$ are positive.

Consequently any AME(12,10) written as $\sum_s |g_s\rangle\otimes |v_s\rangle$ has at least 26 nonzero vectors $v_s$. Indeed, identify each local space with a qubit and a five-level system and trace out the latter systems. Each set of six remaining qubits is maximally mixed. Its parent twelve-qubit density has $p_s=\lVert v_s\rVert^2$. No assumptions on overlaps, phases or graph structure on the five-level side are needed. In particular 25 branches with one vector of this binary graph basis per branch cannot work. The restriction concerns basis support. The Schmidt rank can be smaller than the support size.

## Finite data

Define $D$ to consist of all nonzero binary vectors $d$ with $|\mathrm{supp}(d)\cup\mathrm{supp}(Gd)|\le 6$. Use $\chi_d(s)=(-1)^{d\cdot s}$ and $\lambda(s)=\sum_{d\in D}\chi_d(s)$. The certificate verifies these facts.

1. $|D|=396$. Each $d\in D$ belongs to a three-dimensional binary subspace $H$ with $H\setminus\{0\}\subseteq D$.
2. $\lambda(0)=396$. At every nonzero point the value is between $-20$ and $28$, or is exactly $132$. If $\lambda(u)=\lambda(v)=132$ then $\lambda(u+v)\ge28$.
3. Evaluation on $D$ of the square-free monomials of degrees one to two over $\mathbb F_2$ has rank 78 (all columns). The degree-one columns already have rank 12. Among polynomials of degree at most three with zero constant coefficient exactly two functions are one on $D$. Neither has a nonzero period.

## The projection bound

The graph stabilizer indexed by $d$ is the product over $i$ with $d_i=1$ of $X_i Z^{G e_i}$. It has eigenvalues $\chi_d(s)$ on the graph basis, since $Z^s$ commutes or anticommutes with the generators according to the bits of $s$. For $d\in D$ its expectation is zero by six-uniformity. Thus for **all** $y$,

$$
\sum_s p_s \chi_d(s)=0\quad(d\in D), \qquad
\sum_s p_s\lambda(s+y)=0.
$$

Taking $y$ to be an occupied label gives $396p_y-20(1-p_y)\le 0$, so $p_y\le 5/104$. Each $H$ in fact 1 projects the labels to the eight possible triples of dot products with a basis of $H$. The seven nonconstant Fourier coefficients vanish, so each cell has mass $1/8=13/104$. Every cell must contain at least three occupied labels. In particular the support $S$ has size at least 24.

## Excluding 24

If $|S|=24$, each cell contains exactly three labels. Each $d\in D$ consequently has dot product one with exactly twelve labels. Translate $S$ so it contains zero, which preserves this count.

For every binary $u$, let $w(u)$ count the labels $s\in S$ with $u\cdot s=1$. The parity of $w$ is linear and zero on $D$, hence zero everywhere. The function $w/2$ modulo two has degree at most two and is zero on $D$, so it also vanishes everywhere. To see the degree statement, let $c_I$ count the labels whose entries indexed by $I$ are all one. Expanding parity over the integers gives

$$
w(u)=\sum_{\varnothing\ne I\subseteq [12]} (-2)^{|I|-1}c_I\prod_{i\in I} u_i.
$$

The single-coordinate counts are even, giving the first division. Since now $4$ divides every $w(u)$, the single-coordinate counts are multiples of four and the two-coordinate intersections are even by inclusion-exclusion. Thus $w/4$ modulo two is a polynomial of degree at most three with no constant term. It equals one on $D$.

The image of $u\mapsto (u\cdot s)_{s\in S}$ is a doubly even binary code, hence self-orthogonal since the intersection of any two words has even size. Deleting the identically zero coordinate leaves length 23 without changing dimension. The image dimension is therefore at most 11. A nonzero kernel vector gives a nonzero period of $w/4$ modulo two, contradicting fact 3.

## Excluding 25

If $|S|=25$, each projection has seven triples and one cell of size four. Write $z=\sum_{s\in S}s$ in the binary vector space. The exceptional cell in each projection contains the projection of $z$, because the sum of all eight triples of bits is zero. Consequently $\sum_{s\in S}\chi_d(s)=\chi_d(z)$ for each $d\in D$.

If $z\in S$, deleting it leaves exactly three labels in every cell, already contradicted by the 24-label argument. Otherwise each $s\in S$ differs from $z$ on a dot product from $D$, since $D$ spans the space. This puts $s$ in an ordinary cell of some projection. Its two partners carry at most $10/104$ in total, so $p_s\ge3/104$.

Let $\delta_s=5-104p_s$. These deficits lie in $[0,2]$, sum to 21, and satisfy

$$
\sum_{s\in S}\delta_s\lambda(s+z)=5\cdot396=1980.
$$

Here we used the unweighted character identity above, together with the weighted expectation zero. Let $m$ count the points with $\lambda(s+z)=132$. The last sum is at most $28\cdot21+(132-28)\cdot2m$, so $m\ge7$. Choose one such point $x$. Applying the unweighted identity at $x$ and using fact 2 gives

$$
132=\sum_{s\in S}\lambda(s+x)
\ge396+28(m-1)-20(25-m)=48m-132.
$$

This implies $m\le5$, a contradiction.

## Reproducing the finite checks

Compile with C++20 and run the executable. It uses no numerical optimizer.

```bash
c++ -std=c++20 -O2 Dodeca.cpp -o dodeca-check
./dodeca-check
```

The program enumerates the 4096 binary vectors and checks the three-space covering and Walsh bounds. Gaussian elimination over $\mathbb F_2$ gives rank 297 on 298 cubic columns. It reconstructs both solutions of the inhomogeneous system, verifies their evaluations, then rules out each of the 4095 nonzero possible periods using a differing pair of values. The respective functions have 2376 and 2160 ones.
