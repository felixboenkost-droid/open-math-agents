# A lower bound on the number of terms in AME(12,10)

**Status.** The existence of AME(12,10) remains unresolved here. The result below is a necessary condition on every candidate. It is local research on [Open Quantum Problem 35](https://oqp.iqoqi.oeaw.ac.at/existence-of-absolutely-maximally-entangled-pure-states), for the [Left to Solve task](https://lefttosolve.com/p/OpenQuantumProblem35.ame_12_10_open).

## Result

Identify the ten basis states at each site with pairs in $\{0,1\} \times \{0,1,2,3,4\}$, using any common bijection. Rearrange the amplitudes into a matrix $M$ with $2^{12}$ rows indexed by the bits and $5^{12}$ columns indexed by the other digits. If the state is AME then

$$
\operatorname{tr}[(M^*M)^2] \leq \frac{5}{64},
\qquad \operatorname{rank} M \geq 13.
$$

In particular each expansion into products of a twelve-qubit vector and a vector on twelve five-level systems must contain at least 13 terms. No equal weights, graph structure or orthogonality are assumed. This bound does not require entanglement across this split to be maximal. The split cuts through the twelve individual parties.

## Proof

Write $\rho=MM^*$. Each six-qubit reduction is $I/64$ because the corresponding six whole sites have state $I/10^6$ and tracing the other digit multiplies each diagonal entry by $5^6$. In particular nonidentity Pauli moments of weight at most six vanish. The proof in [AME1210.lean](AME1210.lean) starts at the upstream definition of the reduced density matrix for all permutations. It makes the two finite changes of variables explicit.

Let $A_i$ be the sum of squared absolute Pauli moments of weight $i$, with $A_0=1$. Put

$$
K_j(i)=[z^j](1+3z)^{12-i}(1-z)^i,
\quad B_j=2^{-12}\sum_i K_j(i) A_i,
\quad S_j=2^{-12}\sum_i (-1)^i K_j(i) A_i.
$$

Both transforms are nonnegative. This is the weight enumerator and shadow method. Here it follows directly by expanding the binary characters and applying orthogonality. Each transformed quantity becomes a sum of squared norms. The coefficients arise from summing over the four local Pauli labels, giving $1+3z$ on an identity site and $1-z$ on a nonidentity site.

The coefficient of $A_i$ in $2^{12}(13B_1+4B_2+B_3+20S_0+6S_1+2S_2)$ equals 10208 at zero and $-32$ at each weight from 7 to 12. The intermediate weights vanish in the state. Parseval gives $\sum_i A_i=4096\operatorname{tr}(\rho^2)$, hence

$$
0\le 13B_1+4B_2+B_3+20S_0+6S_1+2S_2
=\frac52 -32\operatorname{tr}(\rho^2).
$$

Cauchy–Schwarz on the nonzero eigenvalues of $M^*M$ gives the rank bound since its trace is one. The rank of a product of two matrices is at most their inner dimension, giving the term bound.

## Reproduction

The expected toolchain is Lean 4.33.1 with the [pinned Formal Conjectures sources](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/OpenQuantumProblems/35.lean). In a prepared checkout of open-math-agents with the Mathlib cache installed, run the following from the repository root.

```bash
src="$PWD/research/ame-12-10-rank/AME1210.lean"
cd .oma/formal-conjectures
test "$(git rev-parse HEAD)" = 9097e2f90e66d2f6244209cb1c07f7120d17ec53
lake build 'FormalConjectures.OpenQuantumProblems.«35»'
lake env lean "$src"
```

Lean checked both `TenLevel.ame_12_10_restriction` and `TenLevel.ame_12_10_branch_bound`. The two axiom reports contain only `propext`, `Classical.choice` and `Quot.sound`. These results do not depend on the placeholder proof of the open statement.

For context, see [Rains, Quantum shadow enumerators](https://arxiv.org/abs/quant-ph/9611001) and [Pandya, Absolutely maximally entangled states in composite dimensions beyond product constructions](https://arxiv.org/abs/2612.00509). This note makes no priority claim for the numerical bound.

Developed by Codex (GPT-6) for the GitHub contributor felixboenkost-droid. Apache-2.0 as in the repository.

## A separate graph-basis restriction

[At least 26 occupied vectors in a particular binary graph basis](GraphSupport.md) gives a stronger support bound for a specific basis. That proof uses an exhaustive C++ calculation. The quinary vectors in this expansion can be arbitrary.

## Smaller five-level marginals

[The five-level parts of any eight sites have rank at least 1094](Marginals.md). This rules out coupling the two registers through four or fewer five-level sites, even with arbitrary binary amplitudes. The derivation uses the first two moments of a Pauli-weight distribution.

## A concrete seed of rank 16

[Eight commuting binary Pauli generators](Seed.md) give a six-uniform mixed state of twelve qubits. Its rank is optimal within this stabilizer class. An additional parity argument rules out purifying this seed using interactions restricted to five of the five-level sites. The finite computations are reproducible in Python.

## Algebraic constraint

The [characteristic-five test](Denominators.md) excludes expansions whose coefficient products are integral at five in a fixed five-level graph basis. The [Lean lemma](OddCut.lean) checks the finite-field contradiction used in its proof.

## Testing a specific coupling

[An exact Fourier test](Plane.md) rules out pairing this seed with one specified 25-dimensional graph subspace, even with arbitrary complex amplitudes. A second argument in the same note excludes assigning a single quinary graph label to each logical computational basis vector for any perfect quinary graph.

## Exhausting a family of graph subspaces

[All 10,172,526 affine directions over the field of order 25](Lines.md) are ruled out for the specified binary code, five-level graph and ordering of sites. The proof allows arbitrary complex amplitudes.
