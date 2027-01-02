# Squares outside a triangle

30 December 2026. Adam asked for a way to analyze the equations of the [39-vertex test](derivations/fringe_equations.md#testing-the-equations-on-39-vertices). This note counts the squares those equations see and records what the count reduces the test to. Everything here is on paper. The census was checked by computer on the rook graph and the eight graphs with parameters $(243,22,1,2)$, outside Lean. Nothing here is in Lean.

## Setting

Let $G$ be any graph with parameters $(99,14,1,2)$ and $`T=\{t_1,t_2,t_3\}`$ a triangle. Put $U_a=N(t_a)\setminus T$, $U=U_1\cup U_2\cup U_3$, $W=T\cup U$ and $O=V\setminus W$, so $|U_a|=12$, $|U|=36$, $|W|=39$ and $|O|=60$. Let $j$ be the number of triangles and $\kappa$ the number of four-cycles of $G[U]$. A square is **exterior** if all four of its vertices lie in $O$.

The structure used below is standard.

* $G[U_a]$ is a perfect matching, given by the six triangles at $t_a$ other than $T$.
* Each $u\in U_a$ has exactly one neighbor in $U_b$ for $b\ne a$, the second common neighbor of $u$ and $t_b$. So $G[U]$ is cubic with $18+36=54$ edges.
* Each $o\in O$ has exactly two neighbors in each $U_a$, its common neighbors with $t_a$. So $o$ has six neighbors in $U$ and eight in $O$.

## The census

**Theorem on paper.** For every triangle, the 4158 nonedges and 2079 squares are distributed as follows. The first column names the endpoint sets of a nonedge or of the two diagonals of a square.

| Nonedges | Count | Squares by their diagonals | Count |
| --- | ---: | --- | ---: |
| $TU$ | 72 | $(TU,TU)$ | 36 |
| $TO$ | 180 | $(TO,UU)$ | 180 |
| $UU$, same wing | 180 | $(UU,UU)$ | $\kappa$ |
| $UU$, different wings | 396 | $(UU,UO)$ | $108-3j-4\kappa$ |
| $UO$ | 1800 | $(UU,OO)$ | $288+3j+2\kappa$ |
| $OO$ | 1530 | $(UO,UO)$ | $396+6j+4\kappa$ |
| | | $(UO,OO)$ | $900-9j-4\kappa$ |
| | | $(OO,OO)$, exterior | $171+3j+\kappa$ |

In particular **exactly $`171+3j+\kappa`$ squares are exterior**, and the other $1908-3j-\kappa$ squares meet $W$.

*Proof.* The nonedge counts follow from the structure above: $3\cdot24$, $3\cdot60$, $3(66-6)$, $3\cdot144-36$, $36\cdot60-360$ and $\binom{60}2-240$.

A nonedge of type $TU$, say $t_a$ and $v\in U_b$, has common neighbors $t_b$ and the neighbor of $v$ in $U_a$. These form another $TU$ nonedge, giving 36 squares.

Two nonadjacent vertices of one wing $U_a$ have no common neighbor in $U$. A vertex of $U_a$ has only its mate in $U_a$, and a vertex of another wing has one neighbor in $U_a$. So their common neighbors are $t_a$ and a vertex of $O$. This pairs the 180 same-wing nonedges with the 180 nonedges of type $TO$.

A vertex $w\in U$ has three neighbors in $U$, one in each wing. Its mate is not adjacent to either cross neighbor, since the edge to the mate lies in the triangle through $t_a$. The two cross neighbors are adjacent exactly when $w$ lies in a triangle of $G[U]$. So different-wing nonedges receive $108-3j$ common neighbors in $U$. A pair with two common neighbors in $U$ is a diagonal of a four-cycle of $G[U]$. Both diagonals of such a cycle join different wings by the previous paragraph. With $\beta_i$ the number of different-wing nonedges with $i$ common neighbors in $U$, this gives $\beta_2=2\kappa$, $\beta_1=108-3j-4\kappa$ and $\beta_0=288+3j+2\kappa$.

Now count common neighbors in $U$ of nonedges inside $O$. The neighborhood of $c\in U$ is a matching of seven edges. One of them is the mate with $t_a$. Each cross edge at $c$ lies in a triangle whose third vertex is in $O$, unless both cross edges lie in a triangle of $G[U]$. So the ten neighbors of $c$ in $O$ span four edges, or five if $c$ lies in a triangle of $G[U]$. The incidences total $36\cdot45-36\cdot4-3j=1476-3j$. Let $n_i$ count the nonedges inside $O$ with $i$ common neighbors in $U$. Then $n_1+2n_2=1476-3j$, and $n_2=\beta_0$ because both count squares with one diagonal in $U$ and the other in $O$. Hence
```math
 n_0=1530-n_1-n_2=54+3j+n_2=342+6j+2\kappa .
```
A square is exterior exactly when its diagonals both have their common neighbors in $O$, so there are $n_0/2=171+3j+\kappa$ of them. The rows $(UU,UO)$ and $(UO,OO)$ are $\beta_1$ and $n_1$. The row $(UO,UO)$ is the remainder. $\square$

The same argument for any graph with $\lambda=1$, $\mu=2$ and valency $k$ gives
```math
 \#\{\text{exterior squares}\}=\tfrac12\Big(N_O-I_U+3(k-2)^2-12(k-2)+3j+2\kappa\Big),
```
with $N_O=\binom{|O|}2-\tfrac12|O|(k-6)$, $I_U=3(k-2)\big(\binom{k-4}2-\tfrac k2+3\big)-3j$ and $|O|=\tfrac12k(k-2)+k-3(k-2)-2$. This is $3465+3j+\kappa$ for $k=22$. At every triangle of the rook graph $j=2$ and $\kappa=3$, and it gives 0.

**Check.** A numerical check counted $j$, $\kappa$ and the exterior squares directly at four triangles in each of the rook graph and the eight graphs G1 to G8 of [Djematene](https://zenodo.org/records/25077279). All 36 counts equal the formula. The sampled values of $j$ run from 2 to 20 and those of $\kappa$ from 3 to 30, with no fixed ratio between them.

For the same set of squares the [exterior test](boundary_turns.md#counting-the-two-families) proves the inequality $8E+3r\le1800$ in Lean, as `boundaryTurn_exterior_count`.

## What the count does to the 39-vertex test

The local system consists of the equations $`(LX)_{ij}=0`$ at the 2628 nonedges meeting $W$. An exterior square occurs only in the equations at $UO$ nonedges, through a term $`X_{ko}`$ with $k\in N(u)\cap O$. It occurs in exactly 24 of them, one for each corner and each of the six neighbors of that corner in $U$. Write the system as $[\Phi_\ell\mid\Phi_e]$ with $\ell$ the $1908-3j-\kappa$ squares meeting $W$ and $e$ the exterior squares. Projecting the kernel onto the $\ell$ coordinates gives
```math
 \dim\ker[\Phi_\ell\mid\Phi_e]\le\dim\ker\Phi_e+\mathop{\mathrm{rank}}\Phi_e+\dim\ker\Phi_\ell .
```
Since the square space is in this kernel,
```math
 \boxed{m\le h_{\rm loc}+171+3j+\kappa,\qquad h_{\rm loc}=\dim\ker\Phi_\ell .}
```
Here $h_{\rm loc}$ is the nullity of the 2628 local equations on the squares meeting $W$, with every exterior square set to zero. Both the equations and the unknowns of this system are local. Also $h_{\rm loc}\ge m-171-3j-\kappa$, since every solution vanishing on the exterior squares lies in the kernel of $\Phi_\ell$.

So $m\le550$ would follow from $h_{\rm loc}\le379-3j-\kappa$ at one triangle, and any $h_{\rm loc}\le551-3j-\kappa$ would improve the current $m\le723$. Neither bound is proved.

## Why the local rank carries the periods

For $X$ in the kernel of the bare 39-column system, $Y=LX$ is symmetric and vanishes on the rows of $W$. It lies in the image of $L$, so it has no block between $E$ and $F$. Its commutator with $A$ therefore has only blocks against the constants, so $[A,Y]=\mathbf1w^t-w\mathbf1^t$. The row of $[A,Y]$ at a vertex of $T$ vanishes since its closed neighborhood lies in $W$, so $w$ is constant and $[A,Y]=0$. Then $Y\mathbf1$ is a multiple of $\mathbf1$ vanishing on $T$, so $Y=Y_E+Y_F$ with images in $E^o$ and $F^o$, the eigenvectors vanishing on $W$. Conversely $L$ maps $\mathop{\mathrm{Sym}}(E^o)\oplus\mathop{\mathrm{Sym}}(F^o)$ into matrices supported on $O\times O$. Hence the kernel of the bare system is exactly
```math
 D\cap\big(\ker L\oplus\mathop{\mathrm{Sym}}(E^o)\oplus\mathop{\mathrm{Sym}}(F^o)\big),
```
and the 153 checks of (O2) remove the $\mathop{\mathrm{Sym}}(E^o)$ summand. By the paper bound (O3) and [`period_rank`](../lean/Conway99/BalancedPeriods.lean),
```math
 298+p-k\le h\le313+p-k ,
```
for the period dimension $p$ and edge kernel dimension $k$. A bound on the rank of the local equations is therefore a bound on $p-k$ within 15, in either direction. The local equations still involve all 2079 squares and their kernel is the square space up to 15 dimensions. This is why the [other local analyses](derivations/local_systems.md#an-explicit-choice-of-39-vertices) stop at the same rank estimate.

## Open

* Bound $h_{\rm loc}$ at one triangle. A triangle with $j=\kappa=0$, if one exists, has exactly 171 exterior squares.
* Equivalently up to the error in (O3), bound $p-k$. The [period target](archive/period_grids.md) $p\le g$ together with the reported bound $g\le63$ would give $m\le361$.

## Reproduce
