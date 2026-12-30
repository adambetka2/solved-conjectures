# Order 11: why no orbit matrix exists

This note gives a short argument for the statement `not_isOrbitMatrix`. It is **not formalized**: the Lean proof is the exhaustive search described in [PROOF.md](../../PROOF.md), Step 18. The argument below uses two standard facts about even integral lattices that were not checked against a source for this note and are not proved in Lean; they are marked (F1) and (F2).

## Setting

Let $R$ be a symmetric $9\times9$ matrix of natural numbers with row sums $14$, five diagonal entries equal to $2$ ("cycle" indices), four equal to $0$ ("coclique" indices), and $R^2+R-12I=22J$. Put

```math
N=R-2J+4I .
```

Then $N$ is symmetric and integral, $N\mathbf 1=0$ and $N^2=7N$, so $N/7$ is an orthogonal projection; its rank is $\mathop{\mathrm{tr}}N/7=(5\cdot4+4\cdot2)/7=4$. The diagonal entries of $N$ are $4$ (cycles) and $2$ (cocliques). From the two possible multisets of a row of $R$ with diagonal $2$, namely $`\{0,0,1,1,2,2,3,3\}`$ and $`\{4,0,1,1,1,1,2,2\}`$, and the four possible multisets of a row with diagonal $0$, every off-diagonal entry of $N$ lies in $`\{-2,\dots,2\}`$.

## The lattice

$N$ is the Gram matrix of nine vectors $n_1,\dots,n_9$ spanning a Euclidean space of dimension $4$; let $\Lambda$ be the lattice they generate. It is integral, and even because all $n_x\cdot n_x$ are even. For $v$ in the dual lattice, $`7v=\sum_x (v\cdot n_x)\,n_x\in\Lambda`$, so $`7\Lambda^*\subseteq\Lambda`$ and $\det\Lambda=7^a$ with $0\le a\le4$.

- (F1) The determinant of an even lattice of rank $4$ is congruent to $0$ or $1$ modulo $4$. Hence $a$ is even.
- (F2) There is no even unimodular lattice of rank $4$. Hence $a\ne0$.
- If $a=4$ then $`\Lambda=7\Lambda^*`$ and every norm in $\Lambda$ is divisible by $7$, but $\Lambda$ contains vectors of norm $2$.

So $a=2$, and $`W=\Lambda/7\Lambda^*`$ is a plane over $\mathbb F_7$ on which the inner product of $\Lambda$ induces a non-degenerate symmetric form. Equivalently, $N$ has rank $2$ modulo $7$ and is the Gram matrix modulo $7$ of the images $\bar n_x\in W$.

## Pigeonhole

A non-degenerate quadratic form on a plane over $\mathbb F_7$ takes each non-zero value at $6$ or at $8$ vectors, so at most $8$ vectors of $W$ have norm $4$, and they form at most four pairs $`\{w,-w\}`$. The five cycle vectors have norm $4$, so two of them, $n_x\ne n_y$, satisfy $\bar n_x=\pm\bar n_y$, and then $N_{xy}\equiv\pm4\pmod 7$. This contradicts $`N_{xy}\in\{-2,\dots,2\}`$.

## Remarks

- The search of the Lean proof meets the same obstruction less directly. An enumeration outside Lean shows that the five cycle rows can be chosen consistently in two ways up to symmetry, and that neither admits a coclique row; in the first of them four of the cycle vectors span a lattice of determinant $128$, which is not of the form $7^a t^2$.
- For a graph $G$ itself the same construction gives the even lattice with Gram matrix $11A+44I-2J$ of rank $54$ and determinant $7^a11^{53}$ with $a$ even; equivalently the rank of $A+4I$ modulo $7$ is odd. This is a necessary condition only.
