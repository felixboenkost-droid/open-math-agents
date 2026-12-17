# A rank-16 seed and a restriction on its purification

We work with the binary and five-level split of each ten-level site. A binary **seed** here means a twelve-qubit density operator whose marginals on every six qubits are maximally mixed. A suitable purification of such a seed is needed. The seed by itself does not give AME(12,10).

## Explicit positive result

Take the following eight pairs of binary masks, written as decimal integers with site zero at the low bit.

| $X$ | $Z$ |
|---:|---:|
| 3851 | 3836 |
| 3159 | 3383 |
| 1268 | 3911 |
| 3647 | 2269 |
| 3167 | 1712 |
| 241 | 39 |
| 643 | 2323 |
| 1401 | 1907 |

Each pair specifies a tensor product of Hermitian Pauli matrices, using $Y$ when both bits are set. [Seed.py](Seed.py) verifies commutation by the binary symplectic form, independence by counting the products modulo signs, and the following weight distribution.

| Weight | 0 | 7 | 8 | 9 | 10 | 11 | 12 |
|---:|---:|---:|---:|---:|---:|---:|---:|
| Count | 1 | 36 | 69 | 56 | 48 | 36 | 10 |

The common $+1$ eigenspace $C$ has dimension $4096/256=16$. Its normalized projection is a seed. Indeed, the projector is the group average, and tracing out any six qubits kills every nonidentity term. The rank 16 is optimal among normalized projections onto binary Pauli stabilizer codes since those ranks are powers of two and [the purity bound](AME1210.lean) gives rank at least 13 for a six-uniform binary density. To apply that bound, take any purification, whose Pauli moments of weights 1 through 6 vanish.

Every logical Pauli class has a representative on some six sites. The script checks this by solving the commutation equations for each six-set and reducing modulo the generators. Hence any six-uniform state supported in $C$ necessarily equals the normalized projection. All 255 nonidentity logical Pauli expectations must vanish.

## Restriction on five-site coupling

**Claim.** If an AME(12,10) has its binary part supported in $C$, the reduced density on the five-level subsystems of *every* seven sites has rank strictly greater than 3125. In particular, even allowing arbitrary operators on the binary side, one cannot start from a product between the binary and five-level registers and couple them by acting on only five of the five-level systems. The remaining seven would have rank at most $5^5$ across that split.

This result uses the following argument and [Seven.py](Seven.py). It is not part of the Lean proof.

### Equality would give a projector with only full binary correlations

Fix seven sites and write $K$ for their seven qubits, $Q$ for their seven five-level factors, and $R$ for the five remaining whole sites. The [marginal bound](Marginals.md) gives rank at least $5^5$ on $Q$. Suppose it is exactly $a=3125$ and restrict $Q$ to its support $A$.

The $R$ marginal is maximally mixed of dimension $D=10^5=32a$, so the density of $KA$ equals $P/D$ for a rank-$D$ orthogonal projector $P$. For every qubit $i$ of $K$, the $R i$ marginal is maximally mixed since it is obtained from a six-site reduction. Its complement, the other six qubits together with $A$, has the same dimension $2D=64a$ and the same spectrum. Thus $\operatorname{tr}_i P=I/2$. Expanding in the Hermitian Pauli basis of $K$ gives

$$
4P=I+F,\qquad F=\sum_g g\otimes M_g,\qquad F^2=2F+3I,
$$

where only strings $g$ of weight seven occur. In addition $g$ must commute with the eight stabilizers when extended by identities to twelve qubits. Anticommutation with a stabilizer forces its expectation against every operator on $A$ to vanish. These are exactly the strings enumerated in Seven.py.

### Three-string relations

Identify Pauli strings modulo phase with binary labels. Put a triple on three different allowed labels if their sum is zero. In such a triple every site carries three distinct nonidentity Paulis. Consequently the three strings pairwise anticommute since seven is odd, and their products are the third string times $\pm i$.

Comparing the $g$ coefficient in the equation for $F^2$ gives

$$
2M_g = \sum_{\{g,u,v\}\text{ a triple}}\pm i[M_u,M_v].
$$

An isolated label therefore has zero coefficient. Also $\sum_g M_g^2=3I_A$ by the constant coefficient. All $M_g$ are Hermitian contractions. The latter follows from the unital positive map

$$
\Phi(X)=\frac{1}{32}\operatorname{tr}_K[(X\otimes I)P],\qquad \Phi(g)=M_g .
$$

For a unit eigenvector $w$ of $M_g$ with eigenvalue $\lambda=\pm1$ one has $\Phi(g X)w=\lambda\Phi(X)w$ for every $X$. To see this, expand $P=\sum_j |v_j\rangle\langle v_j|$ and set $u_{j,w}=(I\otimes\langle w|)v_j$. The nonnegative quantities $\langle u_{j,w}|(I-\lambda g)|u_{j,w}\rangle$ sum to zero. Hence $g u_{j,w}=\lambda u_{j,w}$ for every $j$, giving the asserted identity on taking matrix elements. The same derivation works for the compression of $\Phi$ to any subspace of $A$ by using only vectors in that subspace.

### An even-dimensional subspace can be removed

Suppose there is a triple $\{g,u,v\}$ with both $u$ and $v$ in no other triple, and every triple containing $g$ has at least one other label in no other triple. Let $H$ be the sum of the $+1$ and $-1$ eigenspaces of $M_g$.

First, $M_u$ and $M_v$ are supported in $H$. Their single commutator equations give

$$
2\lVert M_u\rVert_{\rm HS}=\lVert[M_g,M_v]\rVert_{\rm HS}\le2\lVert M_v\rVert_{\rm HS}
$$

and the reverse inequality. In an eigenbasis of the contraction $M_g$, equality implies that the entries can connect only eigenvalues differing by two. This includes the case where both matrices are zero.

Second, $H$ reduces *every* $M_b$. For $b\ne g$ with no common triple, the product $g b$ either has nonzero weight less than seven or has a zero coefficient, so $\Phi(g b)=0$. Hence $M_b$ annihilates $H$. In a triple $\{g,b,c\}$ take $c$ to be a label belonging only to this triple. For $M_g w=\lambda w$ with $\lambda=\pm1$, the identity for $\Phi$ gives $\lVert M_c w\rVert=\lVert M_b w\rVert$. The single commutator for $c$ yields

$$
2\lVert M_b w\rVert=\lVert(M_g-\lambda I) M_b w\rVert.
$$

Thus $M_b w$ lies in the $-\lambda$ eigenspace. The same holds for $M_c w$ since it is proportional to $M_b w$. Hermiticity then gives the reducing property.

The equation for $M_g$ restricted to $H$ is a sum of commutators, so its trace on $H$ is zero. The two eigenspaces have equal dimensions, and $\dim H$ is even. Pass to $H^\perp$. The two leaf coefficients vanish there and their triple can be deleted. All remaining identities, including the constant one, hold on the complement. This works also when $H$ has dimension zero.

### Exhaustive check of the elimination order

For each of the 792 choices of seven sites, Seven.py checks all $3^7$ full-weight strings against the generators and finds an elimination order by the preceding rule. Each row gives the number of triples, the number of labels in at least one triple, and the number of seven-sets.

| Triples | Participating labels | Seven-sets |
|---:|---:|---:|
| 0 | 0 | 395 |
| 1 | 3 | 298 |
| 2 | 5 | 22 |
| 2 | 6 | 65 |
| 3 | 7 | 8 |
| 3 | 9 | 4 |

After all triples have been deleted, every coefficient vanishes, and the constant equation forces the remaining subspace to be zero. Hence $a$ would be even. This contradicts $a=3125$.

Run `python3 Seed.py` and `python3 Seven.py` from this folder. Both use integer operations and the Python standard library. The scripts verify the finite claims. The matrix argument is given above for review.
