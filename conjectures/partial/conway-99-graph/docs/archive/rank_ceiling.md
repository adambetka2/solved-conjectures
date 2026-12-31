# A ceiling from low rank

## Target on 30 December 2026

Keep [Conway's Problem 2](https://oeis.org/A248380/a248380.pdf) and the [locked statement](../../lean/Conway99/MathlibStatement.lean) unchanged. For every graph with Mathlib parameters $99,14,1,2$ lower the ceiling on the dimension $m$ of the [square space](square_correspondence.md) from 723 to 550 without traces or moments.

**It was not reached. The proved interval is still $289\le m\le723$.** This note reduces the target to excluding a single matrix of rank at most 31. The reduction is proved in Lean. The exclusion is open.

## The reduction

Let $E,F$ be the eigenspaces of $A$ at $3$ and $-4$, of dimensions 54 and 44. A [primitive matrix](primitive_rank.md) $Y$ is a member of the square space orthogonal to the 231 triangle rotations. It is determined by its block $B$ from $E$ to $F$, a matrix of size 44 by 54. The complex span $\mathcal P$ of these blocks has dimension $m-231$ by [`pencil_dimension`](../../lean/Conway99/PencilDimension.lean).

The matrices of rank at most $r$ form a cone of codimension $(44-r)(54-r)$. A linear space which meets this cone only in zero has at most that dimension. This is [`rank_equations`](../../lean/Conway99/RankSection.lean), proved through Krull's height theorem. The [earlier note](primitive_rank.md) used it near $r=40$, where the conclusion contradicts existence. Here a middle rank is used and only an upper bound on $m$ is asked for.

| Statement in [RankCeiling](../../lean/Conway99/RankCeiling.lean) | Hypothesis on $\mathcal P$ | Conclusion |
| --- | --- | --- |
| `equations_ceiling` | Zero is the only member of rank at most $r$ at which $t$ given polynomials vanish. Each polynomial vanishes at zero, and $r\le44$. | $m\le231+(44-r)(54-r)+t$ |
| `rank_ceiling` | Every nonzero member has rank above $r$, and $r\le44$. | $m\le231+(44-r)(54-r)$ |
| `middle_rank_test` | Every nonzero member has rank at least 32. | $m\le530$ |
| `lower_rank_test` | Every nonzero member has rank at least 28. | $m\le690$ |
| `forced_middle_rank` | $m\ge551$, and at most 20 polynomials vanishing at zero are given. | Some nonzero member has rank at most 31 and satisfies all of them. |

All five assume a graph with the parameters. The hypotheses concern complex matrices, so excluding rational ones is not enough. The hypothesis of `rank_ceiling` is false for $r\ge40$, by [`forced_rank`](../../lean/Conway99/PrimitiveRank.lean). The ranks 28 and 32 do not conflict with it.

The gain is a change of question. A bound on the dimension of a space becomes a statement about one matrix, and that matrix may be required to satisfy 20 further equations of our choice.

## What a low rank matrix is

Suppose $B$ has rank $r$, and let $Y$ be the symmetric matrix with this block. Then $Y=UV^t+VU^t$ with $r$ columns of $U$ in $F$ and $r$ columns of $V$ in $E$. Write $z_x=(u_x,v_x)\in\mathbb C^{2r}$ for the pair of rows at $x$, with the split form $\langle(u,v),(u',v')\rangle=u\cdot v'+v\cdot u'$. On paper this gives vectors with

* $\langle z_x,z_x\rangle=0$, and $\langle z_x,z_y\rangle=0$ on every edge,
* $\langle z_x,z_y\rangle=-\langle z_a,z_b\rangle$ for the two diagonals of every square,
* sums over the neighbors of $x$ equal to $-4u_x$ and $3v_x$ in the two halves.

For $m\le550$ it is enough that no such arrangement with $r\le31$ comes from a nonzero primitive matrix.

## Evidence

[low_rank.py](https://github.com/adambetka2/solved-conjectures/blob/fcdbcdca1660c17cc9eb6f1bb534a7588c537b8b/conjectures/partial/conway-99-graph/experiments/low_rank.py) looks for members of low rank by alternating between the space and the matrices of rank at most $r$. It works with real matrices in floating point, outside Lean, on three of the graphs with parameters $243,22,1,2$. Their blocks have size 110 by 132. The rank 31 of 44 corresponds to about 77 of 110. The last column is the relative size of the part beyond rank 77 in the best matrix found.

| Graph | $\dim\mathcal P$ | Rank that must occur | Beyond rank 77 |
| --- | ---: | ---: | ---: |
| G7 | 359 | at most 100 | 0.098 |
| G6 | 413 | at most 98 | 0.091 |
| G8 | 436 | at most 98 | 0.087 |

With the rotations left in, the same search finds a matrix of rank 2 in G7 to a relative error of $10^{-12}$. So it does find low rank where it is present. It converges slowly near the ranks that must occur, where the remainder at rank 102 in G7 is still $10^{-3}$. This supports the hypothesis and proves nothing about 99 vertices.

**The rule cannot hold for the whole family.** G1 has $m=2640$, so its primitive space has dimension 1749 and must contain a matrix of rank at most 78 of 110. This is just above the scaled threshold. A proof has to use the parameters 99 and 14.

## The step that fails

A lower bound of 28 for the rank is needed before anything improves. A nonzero entry on a square gives an invertible principal submatrix of order four, so the rank of a nonzero member is at least 2. This is on paper. To continue one needs further entries whose vanishing is known, and the local rules give zeros only on edges and the diagonal. Two adjacent vertices have one common neighbor and other pairs have two, so a triangular pattern built from known zeros stays short. In 4000 random attempts in each of G7, G6 and G1 none forced more than block rank 2. No argument is known between these small ranks and 28.

## Quiet matrices

The other route to 550 is $q\le22$ for the [quiet periods](period_split.md), where $m+k\le528+q$. A quiet matrix is a sum of a part on $E$ and a part on $F$. In G3, G6, G7 and G8 no nonzero quiet matrix lies on one eigenspace alone, and in G5 only a space of dimension 4 does. So in these graphs each part nearly determines the other. If the quiet matrices on $E$ alone were always zero, $q$ would be at most the dimension of the symmetric forms on $F$ vanishing on edges. That is at least 297, so this alone gives no improvement on 723.

## Checks

```sh
lake build +Conway99.RankCeiling
cd conjectures/partial/conway-99-graph/experiments
uv run --no-project --with numpy --with scipy python low_rank.py 7 77
uv run --no-project --with numpy --with scipy python low_rank.py 7 2 --rotations
uv run --no-project --with numpy --with scipy python period_split.py 5 pieces
```

A reader who had not seen the proofs translated the five statements and found that they match the table. No search of prior work outside the repository was made for this use of the rank bound, so priority is unchecked.
