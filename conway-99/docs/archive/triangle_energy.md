# Triangle energy

## Target on 29 December 2026

Keep [Conway's Problem 2](https://oeis.org/A248380/a248380.pdf) and the [locked statement](../../lean/Conway99/TransportEnergy.lean) unchanged. For every finite simple graph with Mathlib parameters $99,14,1,2$ and no symmetry assumptions, test $k\le11$ for the [rational edge kernel](square_correspondence.md). Together with the previous results this would yield $45+\kappa\le b\le878+\kappa$ and $287\le m\le1120$. These inequalities by themselves would leave the existence question open.

On the ordered edges use $H$ and $K$ for the sums over both arrival orientations of the one-step and two-step matrices in [square correspondences](square_correspondence.md). Write $J$ for summation over the three cyclic turns, $R=3I-J$, $E$ for the [pulse](../../lean/Conway99/BalancedDiagonal.lean) and $S$ for the [vertex correction](../../lean/Conway99/BalancedStars.lean). Test the operator
```math
 (4K-21H+6JH)R+S+20E.
```
The proposed multiplier is $4122$ with mean squared row norm at most $146880$. The extra term $JH$ uses all three starting edges of each triangle. To estimate its cost, use the third point of the starting edge and count arrivals in the neighborhood of that point. [Davis and Codex](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/conway-99-transport/holonomy/fixed.md) use adjacency between third points to detect prisms. The present estimate needs both the prism returns and paths that turn inside a triangle.

## Third points and turns

Use $\langle X,Y\rangle=\sum_{a,b} X_{ab}Y_{ab}$ on the $n=1386$ ordered edges. Put $N=JH$, $p=\langle H,K\rangle$, $t=\langle H,K(J-I)\rangle$. These counts include both orders of the arriving edge. The [turn budget](../../lean/Conway99/TurnLoss.lean) is
```math
p+t\le24n.
```
Indeed, for each fixed departure $a$, two one-step destinations with adjacent first coordinates can give at most one bent arrival between the two orders, as in [the earlier triangle estimate](square_correspondence.md#the-edge-kernel). When the destinations are themselves parallel neighbors, neither order permits a bent arrival. The first coordinate already fixes the destination. Counting this case as one ordinary arrival gives the joint bound.

Write $z_a$ for the third point of $a$ and $\eta_{ab}=A_{z_a z_b}$. On an ordered square with opposite edges $a,b$, exchange these edges for the other pair of sides $d,e$. There is one two-step route from $d$ to $e$ exactly when the two third points on $a,b$ are adjacent. Its middle edge is $z_a z_b$. The exchange is an involution, so [prism_mass](../../lean/Conway99/PrismReturns.lean) gives $\langle H,\eta\rangle=p$.

For $b=(u,v)$ put $Z_{ab}=A_{z_a u}+A_{z_a v}$. If $d$ is a one-step destination from $a$, the third point $z_a$ is distinct from and nonadjacent to both endpoints of $d$. For each endpoint of $d$ there are two common neighbors with $z_a$. Only the possible common neighbor $z_d$ is excluded on the second step. Thus the sum of $Z_{ab}$ over the twelve second steps is $4-2\eta_{ad}$. Deleting the return to $a$ and including both arrival orders gives [third_mass](../../lean/Conway99/ThirdContact.lean),
```math
\langle K,Z\rangle=48n-2p.
```

On a two-step route from $a=(x,y)$ to $b=(u,v)$ put $c=A_{xu}+A_{yv}$. Then
```math
 K_{ab}+Z_{ab}\le4+2H_{ab}+N_{ab}-3c.
```
For $c=0$ the usual upper bound on $K_{ab}$ is four. If $Z_{ab}>0$, one common neighbor for either departure endpoint and the relevant arrival endpoint is $z_a$. That vertex is unavailable as a middle endpoint, leaving at most one route in each arrival order. For $c>0$ the two-step count is at most one. A positive contribution to $Z$ gives a one-step arrival from a different edge of the starting triangle. When $c=2$ there is a direct one-step arrival as well. Multiplying by the oriented path counts and summing gives [third_energy](../../lean/Conway99/ThirdEnergy.lean),
```math
\|K\|_F^2\le864n+5p+t.
```

## Squared norm

Write $C=4K-21H+6N$. The [triangle pairings](../../lean/Conway99/TurnedTrace.lean) and [vertex pairings](../../lean/Conway99/TurnedStars.lean) give
```math
\begin{aligned}
 \|C\|_F^2&\le20952n-40p+64t,\\
 \langle C,C(J-I)\rangle&\ge-288p-120t,\\
 \langle C,S\rangle&\le-240n-24p-8t.
\end{aligned}
```
In the second line the prism contribution comes from $\langle H,N(J-I)\rangle=2p$. For an actual one-step move, its two other destination edges are reached from the other starting edges exactly when the third points are adjacent.

By [turned_energy](../../lean/Conway99/TurnedEnergy.lean) the squared norm of $B=CR+S+20E$ is
```math
\begin{aligned}
\|B\|_F^2
 &=6\|C\|_F^2-3\langle C,C(J-I)\rangle+6\langle C,S\rangle+5904n\\
 &\le130176n+480p+696t\le146880n-216p.
\end{aligned}
```
On symmetric edge-kernel weights the operators $H,K$ act by $-22,218$. The triangle sum is zero, so $R$ acts by three and $N=JH$ kills the weights. The vertex correction acts by zero and the pulse acts by six. This gives the multiplier $3(4\cdot218+21\cdot22)+20\cdot6=4122$. The [rank estimate](../../lean/Conway99/TurnedRank.lean) reads
```math
4122^2 k+216p\le203575680<203890608=12\cdot4122^2.
```

## Consequences

Theorems [turned_kernel, turned_bounds and turned_primitive](../../lean/Conway99/TurnedRank.lean) give
```math
 k\le11,\qquad 45+\kappa\le b\le878+\kappa\le889,\qquad
 287\le m\le1120,\qquad 56\le\dim P_c\le889.
```
Here $P_c$ is the [primitive space](square_correspondence.md#testing-lifts-from-edge-weights) for any ordering $c$ of each triangle. These are necessary conditions. To contradict the displayed lower bound it suffices to obtain $b\le44+\kappa$. The [rank comparison](../../lean/Conway99/ReflectedOverlap.lean) converts this to rank at least $1342$ for the reduced contact operator. The fourth moment gives $508$.

## Verification

Run `lake build +Conway99.TurnedRank` for the targeted build. The seven statements from `turn_budget` through `turned_primitive` in the [audit](../../lean/Conway99/Audit.lean) passed blind statement review. Their axiom lists contain only `propext`, `Classical.choice` and `Quot.sound`. The joint export with the preceding 73 statements passed `leanchecker-paranoid --from-export`.
