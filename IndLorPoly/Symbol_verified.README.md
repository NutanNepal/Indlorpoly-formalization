# The symbol and its base polytope

[Symbol_verified.lean](Symbol_verified.lean) uses variables in the order
$(y,u)$. An exponent pair $(\beta,\delta)$ belongs to `symLattice S κ` when
there is an $\alpha\leq\kappa$ with an $S$-matching from $\alpha$ to
$\beta$ and $\delta=\kappa-\alpha$.

## From exponent pairs to bases

In [SymbolBase.lean](SymbolBase.lean), let $N(y_j)=S_j$ and $N(u_i)=\{i\}$.
The rank of a set of variables $A$ is

$$
r(A)=\sum_{i\in\bigcup_{v\in A}N(v)}\kappa_i.
$$

A matching sends $\alpha_i$ units from input $i$ to outputs and the remaining
$\kappa_i-\alpha_i$ to $u_i$. Conversely, the base inequalities allow each unit
of demand to be assigned a distinct coordinate in an available block by Hall's
theorem. Only block $i$ can supply $u_i$. Removing those assignments leaves the
required matching. See [BlockMatching.lean](BlockMatching.lean) for the lifting proof.

## Normalization and realizability

[`symbolIS_eq_smul_latticeEGF`](SymbolEGF_verified.lean) and
[`theorem_2_2`](SymbolBase.lean) use the normalization

$$
\operatorname{sym}_{I_S}(y,u)=
\kappa!\sum_{(\beta,\delta)\in B}
\frac{y^\beta u^\delta}{\beta!\,\delta!},
\qquad \kappa!=\prod_i\kappa_i!.
$$

Here $B$ consists of all nonnegative integer vectors satisfying the rank
inequalities and total-rank equality. [`support_symbolIS`](SymbolSupport_verified.lean)
converts the pairs to finitely supported exponent vectors.

[`LinearlyRealizable`](Cited.lean) uses sums of subspaces. Each block has
$\kappa_i$ independent coordinates, and each variable spans the blocks in its
neighborhood. The [paper](../enq-ilavp.pdf) uses dimensions of projections.
The equivalence of the two definitions remains to be formalized.

[Exchange for integer bases](BaseExchange.lean) shows that $B$ is M-convex.
[`isLorentzian_symbolIS`](LorentzianEGF.lean) then proves Lorentzianity of
the scaled exponential generating polynomial. In [Theorem 1.3](Lorentzian.lean)
the identity $\kappa!/(\alpha!(\kappa-\alpha)!)=\prod_i\binom{\kappa_i}{\alpha_i}$
converts the divided-power expansion to the bounded symbol used by the
operator theorem. The [volume criterion](../FORMALIZATION_PLAN.md) remains open.
