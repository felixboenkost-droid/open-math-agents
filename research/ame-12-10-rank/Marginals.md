# A restriction on where the binary and five-level parts can interact

A candidate AME(12,10) must have **rank at least 1094 on the five-level subsystems of any eight sites**. Consequently, starting from a product between the binary and five-level registers, no operation involving only the binary register and at most four five-level sites can produce this state. This includes nonunitary linear filters with postselection on the acted-on registers.

The result follows from a low-degree moment bound. The proof here is mathematical, with [exact arithmetic to reproduce the constants](Marginals.py). It is independent of the graph selected in [the graph-basis argument](GraphSupport.md). The [Lean result](AME1210.lean) treats the separate split using all twelve sites.

## Derivation

Choose $m$ sites, $7\le m\le12$, and identify the system at each selected site with a qubit and a five-level system. This can be done in arbitrary local bases. Let $B$ be the collection of these $m$ qubits, $Q$ the $m$ five-level factors, and $R$ all remaining whole sites. Write $D=10^{12-m}$ and let $\rho$ be the density on $BQ$. The $R$ marginal is maximally mixed, so $\operatorname{tr}\rho^2=1/D$.

For an $m$-qubit Hermitian Pauli string $P$, including the identity, set

$$
T_P=\operatorname{tr}_B[(P\otimes I)\rho],
\qquad w_P=\frac{D}{2^m}\operatorname{tr}(T_P^*T_P).
$$

The $w_P$ form a probability distribution by orthogonality of Pauli strings. Its mass at the identity is $(D/2^m)\operatorname{tr}(\rho_Q^2)$. For a subset $U$ of $s\le m-6$ of the qubits, orthogonality after tracing out $B_U$ gives

$$
\Pr[P|_U=I]
 = \frac{D}{2^s}\operatorname{tr}(\rho_{B_{\bar U}Q}^2)
 = \frac{D}{2^s}\operatorname{tr}(\rho_{B_U R}^2)
 = 4^{-s}.
$$

The middle equality uses purity of the total state. The final one uses the AME requirement on the $s+(12-m)$ whole sites covering $B_U R$ and then traces out the unused five-level factors. Thus the indicators of nonidentity on each qubit agree up to order $m-6$ with independent Bernoulli variables of mean $3/4$. The weight $W$ of $P$ has the same moments through that order as $X\sim\mathrm{Binomial}(m,3/4)$.

For $m=8$ take $F(w)=(6-w)(7-w)$. This is nonnegative on integer weights. Its expectation is $3/2$, using $\mathbb E X=6$ and $\operatorname{Var}X=3/2$. Therefore

$$
42\Pr[W=0]\le\mathbb E F(W)=3/2,
\qquad
\operatorname{tr}(\rho_Q^2)\le\frac{2^8}{10^4\cdot28}.
$$

Cauchy–Schwarz on the eigenvalues gives $\operatorname{rank}(\rho_Q)\ge 4375/4$, hence at least 1094.

## Other subset sizes

For each row, use $F(w)=\prod_{a\text{ in list}}(a-w)$. The listed polynomials have degree at most $m-6$ and are nonnegative on all integer weights $0,\ldots,m$. This gives the following necessary bounds.

| Selected sites | Roots | Upper bound on identity mass | Minimum rank after rounding up |
|---:|:---|---:|---:|
| 7 | 7 | 1/4 | 3125 |
| 8 | 6, 7 | 1/28 | 1094 |
| 9 | 6, 7, 9 | 1/112 | 219 |
| 10 | 6, 7, 8, 9 | 11/5376 | 48 |
| 11 | 6, 7, 8, 9, 11 | 11/21504 | 10 |

Run `python3 Marginals.py` to check the arithmetic. For twelve sites the additional spin-flip inequalities in the Lean proof give rank at least 13.

## Consequence for constructions

Suppose an initial pure five-level state is combined with an independent binary state and all interaction with the five-level register is confined to four sites. Choose the other eight five-level factors as $Q$. Before the interaction, the Schmidt rank across $Q$ versus the rest is at most $5^4=625$. Applying a linear map on the other side cannot increase that rank. Local basis changes of the twelve whole sites afterwards do not help, since they can be undone without affecting the AME property. This contradicts the eight-site bound.

The argument also rules out any sum of terms whose five-level factors all arise by acting on the same four sites of a fixed five-level state. Their common support on the untouched eight sites has dimension at most 625. For five interacting sites, the analogous rank ceiling is 3125 and matches the seven-site lower bound. That equality calls for further analysis.
