# A finite obstruction for a specified pair of subspaces

This test allows arbitrary complex amplitudes. Fix the binary code $C$ of [Seed.md](Seed.md), of dimension 16. On the five-level side take the 25 graph-basis vectors $G_{Lt}$ for $t\in\mathbb F_5^2$. The [graph matrix and the two columns of $L$](Plane.py) are explicit. The graph comes from Bevins and Bidav via [Kitamura](https://github.com/KitaKen1/ame-11-10-lean/blob/6b7d009a43970587a3386b690221bec4339ce271/lean/QuinaryGraph.lean). The plane was chosen during this search.

**Claim.** There is no AME(12,10) in this $16\times25$ product of subspaces. The statement concerns the specified code, graph, plane and alignment of sites. Other subspaces are not ruled out.

## Why an arbitrary vector would have exactly 16 active columns

Write the candidate as $\sum_t b_t\otimes |G_{Lt}\rangle$ with $b_t\in C$. For a six-set $S$ with complement $T$, put

$$
K_S=L_S^\top \Gamma_{T,S}^{-1} L_T.
$$

All 924 inverses exist, as checked by elimination and substitution. For a displacement $h$ on the plane, the five-level Weyl operator supported on $S$ shifting by $Lh$ has translation $a_S=-\Gamma_{T,S}^{-1}L_T h$ by the [graph-basis calculation](Denominators.md). Its phase on label $t$ is a common factor times $\zeta^{t^\top K_S h}$.

Let $P$ denote a logical Pauli on $C$. If it has a physical representative on $S$ and $h\ne0$, the AME moment condition is

$$
\sum_t \zeta^{t^\top K_S h} \langle b_{t+h}|P|b_t\rangle =0.
$$

A phase in the choice of physical representative cancels from this zero equation. For $P=I$ the frequencies $K_S h$ cover all 25 possibilities for each nonzero $h$. This is checked in Plane.py for six representative directions. Nonzero scalar multiplication permutes the frequencies. Fourier inversion implies that the nonzero columns are orthogonal. Since $\sum_t b_t b_t^*=I_C/16$ by the logical coverage check in Seed.py, exactly sixteen columns are active, each of norm $1/4$. Denote their set by $D$ and write $u_t=4b_t$ there.

## Excluding every active set

Fix $h\ne0$ and let $E=D\cap(D-h)$. There are at least seven elements. For each nonidentity logical Pauli $P$, the frequency rows above form a Fourier submatrix on columns $t\in E$. If it has full column rank then all entries $\langle u_{t+h}|P|u_t\rangle$ vanish. The identity entries already vanish. But for any fixed $t\in E$,

$$
\sum_{P}|\langle u_{t+h}|P|u_t\rangle|^2=16
$$

by Parseval for the 256 logical Pauli operators, each of squared Hilbert–Schmidt norm 16. Each summand is at most one. At least sixteen nonidentity matrices must therefore fail the full rank test for **each** nonzero displacement.

[PlaneCheck.cpp](PlaneCheck.cpp) checks the contrary. It enumerates the sixteen-element sets modulo translations, equivalently sets of nine holes. The translation action is free since nine is not a multiple of five. There are $\binom{25}{9}/25=81719$ orbits. The program tries displacements ordered by the size of $E$, stopping as soon as fewer than sixteen matrices remain possible. It tests full rank by reduction of the cyclotomic integer entries modulo 11 using the primitive fifth root 3. A nonzero minor after reduction certifies a nonzero complex minor. Failure of the finite-field test is conservatively counted as a possible survivor.

For $h=c h_0$ it suffices to use the rows for $h_0$, keeping the actual columns $E$ for $h$. Replacing $\zeta$ by $\zeta^c$ is a field automorphism over the rationals, so preserves vanishing of complex minors. The two opposite shifts have translated column sets. Translating all columns rescales rows by nonzero scalars. These observations justify the six row lists, the twelve displacement representatives and the cache.

## Reproduction

```bash
c++ -std=c++20 -O3 PlaneCheck.cpp -o plane-check
python3 -B Plane.py | ./plane-check
```

Observed result: 52,485 distinct cached systems, 81,719 translation classes, worst upper bound 4, zero unresolved. No floating-point rank decisions enter this calculation.

## A related obstruction without fixing the plane

For the same binary code one can exclude any assignment of a single quinary graph label to each member of a logical computational basis, with arbitrary complex coefficients. Here use any quinary graph with all six-by-six cross blocks invertible.

Index the binary basis by $i\in\mathbb F_2^4$ so the logical Paulis act as signed translations. The maximally mixed binary marginal forces all sixteen coefficients to be nonzero and the graph labels $t_i$ to be distinct. Fix a nonzero binary flip $f$ and a quinary difference $d=t_{i+f}-t_i$ that actually occurs. For every $z\in\mathbb F_2^4$, choose a six-set supporting a representative of $X^f Z^z$. Use the quinary Weyl shift $d$ on that set. The unknown products $c_i\overline{c_{i+f}}$, for indices with this difference, solve a homogeneous system with entries $(-1)^{z\cdot i}$ times fifth roots of unity, after removal of common phases. Modulo $1-\zeta$ the matrix becomes a column subset of the order-16 Walsh matrix over $\mathbb F_5$, which has independent columns since its Gram matrix is $16I$. It therefore has full column rank over the complex numbers as well. This contradicts the nonzero products. Only the coefficient matrix was reduced, so no assumption on denominators of the unknowns is needed.
