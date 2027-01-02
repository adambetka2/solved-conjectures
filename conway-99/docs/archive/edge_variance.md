# Edge variance

## Target on 30 December 2026

Keep [Conway's Problem 2](https://oeis.org/A248380/a248380.pdf) and the [locked statement](../../lean/Conway99/MathlibStatement.lean), including asymmetric graphs. For every finite graph with Mathlib parameters $99,14,1,2$ seek a rational upper bound on the [square dimension](square_correspondence.md) toward $400$.

On centered opposite signs take $K=PL^2P/2$ and $T=PLP$, where $P$ projects to opposite signs and $L(X)=AX+XA+X$. Compress to the centered space at both ends. Let $S$ lift thin weights to opposite signs by the [edge section](edge_rank.md). Set $B=KS$, $D=B^*B$, $G=S^*KS$. The [ring argument](ring_patterns.md) bounds $m$ by 723 using only second moments. Test a lower bound for $\mathop{\mathrm{tr}}(B^*KB)$ by splitting off the edge directions and retaining the $TB$ term. In particular test the efficiency of the estimate, with any rational $u$,
```math
\mathop{\mathrm{tr}}(B^*KB)\ge2u\mathop{\mathrm{tr}}D-u^2\mathop{\mathrm{tr}}G+\tfrac12\|TB\|^2.
```
This would use the orthogonality of $LS$ to all opposite signs. The point is to find information on the remaining term without enumerating chains of squares.
