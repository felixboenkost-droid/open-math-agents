# A family of 10,172,526 quinary planes

**Claim.** Take the specific twelve-qubit subspace $C$ of [Seed.md](Seed.md) and the symmetric five-level graph $\Gamma$ in [Plane.py](Plane.py), in the given site order. No AME(12,10) supported on $C$ on the binary side can have its five-level graph labels confined to an affine line over the field of order 25 defined below. All complex coefficients on the product subspace are allowed.

This is a finite exclusion for one family, not a proof of nonexistence of AME(12,10). In particular there are many two-dimensional spaces over the field of order five that are not lines over the field of order 25.

## Family and enumeration

Over $\mathbb F_5$ let $R=-\operatorname{diag}(A)-\Gamma\operatorname{diag}(B)$ with

$$
A=(3,3,2,1,3,2,2,0,3,2,4,0),\qquad B=(1,2,2,2,2,2,2,2,2,2,2,2).
$$

The script checks $R^2=2I$. Since 2 is a nonsquare, multiplication by a square root of two acting as $R$ makes the label space a six-dimensional vector space over $\mathbb F_{25}$. Each direction gives a plane with matrix $L=[\ell,R\ell]$ for a nonzero label $\ell$. Offsetting this plane translates all graph labels, a product of local phase gates, so it suffices to check linear planes.

The first six coordinate vectors together with their images under $R$ form a basis over $\mathbb F_5$ (checked by inversion). In this basis, normalize the first nonzero pair of coefficients to $(1,0)$ by multiplying $\ell$ by a nonzero field scalar. The subsequent pairs are arbitrary. This yields exactly $(25^6-1)/24=10\,172\,526$ directions.

## Grouping the cuts

Let $b_t\in C$ be the binary coefficient vectors. For each oriented six-site side $S$ and its complement $T$, use the [Fourier equations](Plane.md) with

$$
K_S=L_S^\top \Gamma_{T,S}^{-1} L_T .
$$

Write $K_S=\left(\begin{smallmatrix}a&b\\ c&d\end{smallmatrix}\right)$. For fixed $\ell$, both $b+c$ and $d+2a$ are independent of $S$. To verify this [Lines.py](Lines.py) computes every coefficient of these two quadratic forms in the twelve base-five coordinates and checks they agree for all 462 cuts. Transposition covers the complementary orientations. Thus two sides have the same $K$ exactly when the keys $(a,b-c)$ agree. Transposition negates the second key, and a symmetric matrix has second key zero.

Let $E_K$ be the union of logical Pauli classes visible on at least one side with this $K$. For every $P\in E_K$ and nonzero $h\in\mathbb F_5^2$,

$$
\sum_t \zeta^{t^\top Kh}\langle b_{t+h}|P|b_t\rangle=0 .
$$

Here $\zeta=\exp(2\pi i/5)$. The zero shift gives $\sum_t b_t b_t^*=I_C/16$ by the logical coverage check. Three exact tests now suffice.

## Test 1 — Anticommuting groups

For a nonempty symmetric group $K$ define the vector

$$
u=\sum_t \zeta^{-t^\top Kt/2}b_t.
$$

Expanding $\langle u|P|u\rangle$, the terms at shift $h\ne0$ vanish by the preceding equation, multiplied by $\zeta^{h^\top K h/2}$. The zero shift therefore gives $\|u\|=1$ and zero expectation at every nonidentity $P\in E_K$.

Choose Hermitian representatives of the logical Paulis, and put $r_P=\langle u|P|u\rangle$. Purity of this four-qubit vector gives $\sum_{P\ne I}r_P^2=15$. For any pairwise anticommuting group $D$ of Paulis the sum over that group is at most one. Indeed $(\sum_{P\in D}r_P P)^2=(\sum_{P\in D}r_P^2)I$ and the squared mean cannot exceed the mean square. If the remaining nonidentity Paulis can be partitioned into at most 14 such groups this is impossible. The program uses a greedy partition only for positive certificates. Failure to find a partition does not exclude anything.

## Test 2 — Full coverage

Symmetry of $K$ is not needed here. If $E_K$ covers all 256 classes, then at any nonzero shift the entire matrix $\sum_t\zeta^{t^\top Kh} b_t b_{t+h}^*$ is zero, by nondegeneracy of the trace pairing with the Pauli basis.

But this is $B_0 W B_0^*$ where $B_0$ is the $16\times25$ matrix of columns $b_t$ and $W$ an invertible monomial matrix. The matrix $B_0$ has rank 16. The displayed product cannot vanish since the 16-dimensional image of $W B_0^*$ cannot fit in the 9-dimensional kernel of $B_0$.

## Test 3 — Principal minors

Return to symmetric $K$ and $u$ from Test 1. Write $H_{P,Q}$ for the sign of commutation of logical Paulis and $x_P=r_P^2$. Expanding the rank-one projector $D=uu^*$ in this orthogonal basis gives

$$
x_P=\operatorname{tr}(DPDP)=\frac{1}{16}\sum_Q H_{P,Q}x_Q .
$$

The only possibly nonzero coordinates are $I$ and the classes missing from $E_K$. Call this set $J$. Then $(16I-H)_{J,J}x_J=0$, with $x_I=1$. A nonzero determinant modulo the prime 1009 proves nonsingularity over the reals, yielding a contradiction. A failed determinant test by itself gives no conclusion.

## Reproduction and limits

Use Python 3.10+ and a C++20 compiler on a little-endian machine. The Python script imports the graph and generator data from its two companion files. It writes the coefficients and Pauli tables to standard output in binary form.

```bash
set -o pipefail
c++ -std=c++20 -O3 -march=native Lines.cpp -o check-lines
python3 -B Lines.py | ./check-lines
```

| First successful exclusion | Directions |
|---|---:|
| Anticommuting groups | 10,158,440 |
| Full coverage | 1,572 |
| Principal minor nonzero modulo 1009 | 12,514 |
| Unresolved | 0 |

All 10,172,526 directions were checked. [Lines.cpp](Lines.cpp) enumerates the base-five digits recursively and updates the quadratic forms when a digit is added. Only modular arithmetic, finite sets and integer operations enter the certificates. The argument connecting those certificates to quantum states is given above. It is not a Lean theorem.
