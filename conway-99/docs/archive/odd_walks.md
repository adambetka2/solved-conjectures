# Odd walks on ordered edges

For [Conway's Problem 2](https://oeis.org/A248380/a248380.pdf), assume a finite simple graph $G$ with `G.IsSRGWith 99 14 1 2`. See the [reduction to regularity](../../lean/Conway99/MathlibStatement.lean). On a square $xuyvx$, move $(x,u)$ to $(v,y)$. This is an edge of [`oppositeGraph G`](../../lean/Conway99/OddWalks.lean). Ordered pairs that are not edges are isolated. The only steps are square moves.

[Cinna Davis and OpenAI Codex](https://raw.githubusercontent.com/1337isnot1337/solved-conjectures/main/results/conway-99-transport/README.md) study connectivity under these moves. The question here is whether the parity of the number of moves is determined by the two arrows. [`Conway99.Transport.odd_return`](../../lean/Conway99/OddWalks.lean) gives an odd closed walk from each ordered edge back to itself. Consequently both parities are possible between any two arrows joined by a walk. This proof uses no connectivity hypothesis or result and gives no specified length. It leaves existence of $G$ open.

## Why opposite signs fail

Write $W$ for an integer matrix supported on ordered edges. Assume $W_{xu}=-W_{vy}$ for every square as above. There is no condition on $W_{ux}$ in terms of $W_{xu}$. For any triangle $`L=\{x,y,z\}`$ let
```math
 g_{x,L}=\sum_{u\in N(x)\setminus L} W_{xu}.
```
Each such $u$ has a unique neighbor in $N(y)\setminus L$. Indeed $y,u$ are nonadjacent, have $x$ as a common neighbor and have exactly one other. The reverse correspondence gives a bijection. Thus $g_{x,L}=-g_{y,L}$. Cycling around $L$ gives $g_{x,L}=0$.

If the row sum is $d_x$, then $W_{xy}+W_{xz}=d_x$ on every triangle at $x$. Summing over the seven triangles gives $d_x=7d_x$, whence $d_x=0$. The transpose satisfies the same hypothesis, so its row sums and pair sums vanish too.

Let $A$ be the adjacency matrix. On an edge $xy$, the unique common neighbor $z$ gives $`(WA)_{xy}=W_{xz}=-W_{xy}`$. On a distinct nonedge, the two paths around its square give $`(WA)_{xy}=-(AW)_{xy}`$. The diagonal entries vanish by the row and column sums. We obtain
```math
 S=WA+W=-AW-W.
```
Since $A^2+A=12I+2J$, we have $SA=12W$ and $AS=-12W$. Substituting for $S$ in $AS=-SA$ gives $AWA+AW=AWA+WA$, hence $AW=WA$. Now $S=-S$, so $S=0$ and $W=0$. This is [`opposite_zero`](../../lean/Conway99/OppositeSigns.lean).

To deduce the walk statement fix an arrow and give each arrow the indicator of being reachable in an even number of moves minus the indicator of being reachable in an odd number. Every move exchanges the two indicators. The difference therefore vanishes, and the zero-step walk gives the desired odd return. For any abelian group of weights with the same sign condition, this return implies $w+w=0$ at every arrow by [`opposite_torsion`](../../lean/Conway99/OddWalks.lean).

## A matrix consequence

If $W^t=-W$ and both $W$ and $AW+WA$ vanish off edges, then $W=0$ by [`skew_kernel`](../../lean/Conway99/OppositeSigns.lean). With $a,b,c,d$ the four edge values in cyclic order, the entries on the two diagonals give $a+b=c+d$ and $b+c=d+a$. Thus $a=c$ and $b=d$, exactly the sign rule when the opposite edge is read in parallel order. This consequence concerns integer matrices.

## Verification

Run the following from the repository root.

```sh
lake build +Conway99.OddWalks
lake env lean --stdin <<'LEAN'
import Conway99.OddWalks
#print axioms Conway99.Transport.opposite_zero
#print axioms Conway99.Transport.skew_kernel
#print axioms Conway99.Transport.opposite_torsion
#print axioms Conway99.Transport.odd_return
LEAN
lake env leanexport Conway99.OddWalks -- \
  Conway99.Transport.opposite_zero \
  Conway99.Transport.skew_kernel \
  Conway99.Transport.opposite_torsion \
  Conway99.Transport.odd_return > /tmp/odd_walks.export
lake env leanchecker-paranoid --from-export /tmp/odd_walks.export
```

The four roots reported only `propext`, `Classical.choice` and `Quot.sound`. The kernel accepted the joint export. An independent reader checked the statements and definitions without reading their proofs.
