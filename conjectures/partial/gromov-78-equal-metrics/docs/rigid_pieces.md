# Finite rigid motions

For [question 78](https://www.ihes.fr/~gromov/wp-content/uploads/2018/08/nash-copy-Oct9.pdf#page=69), the existing folding construction suggests looking at pairs related pointwise by a finite list of rigid motions. [`piece_exclusion`](../lean/Gromov/EqualMetrics/RigidPieces.lean) gives an obstruction for that entire class in the interval $n\le q<2n$. The [statement](../lean/Gromov/EqualMetrics/PlaneTarget.lean) is separate from the unrestricted immersion question.

## Statement

Take $q=n+p$ with $0\le p< n$. Write $D=[-1,1]^n$ and let $\pi$ denote projection to the first $n$ coordinates. Let $F,G:\mathbb R^n\to\mathbb R^q$ be $C^1$ with $F$ immersive. Suppose that for each $x\in D$, $G(x)=A F(x)+b$ for some member $(A,b)$ of a finite list of Euclidean motions. The choice can vary arbitrarily with $x$. There is an $\varepsilon>0$ depending only on the dimensions such that $`\|\pi F(x)-x\|_\infty<\varepsilon`$ and $`\|G(x)\|_\infty<\varepsilon`$ cannot both hold throughout $D$.

## Proof

Use homogeneous coordinates in $\mathbb R^q\times\mathbb R^q\times\mathbb R$. To each motion associate the linear graph of $(v,t)\mapsto Av+tb$, keeping the last coordinate $t$. At $x$ take the contact plane spanned by $(F(x),G(x),1)$ and the vectors $(dF_xu,dG_xu,0)$. Its dimension is $n+1$ by injectivity of $dF_x$.

At least one motion graph contains the entire contact plane. The closed value-equality sets cover the cube. Outside the finite union of their frontiers, differentiate on an interior to obtain equality of derivatives for one motion. The contact conditions are closed, so the cover extends to the whole closed cube. See [MotionGraphs](../lean/Gromov/EqualMetrics/MotionGraphs.lean).

Intersect all motion graphs containing the contact plane at $x$ to obtain $P(x)$. Only finitely many subspaces occur. For each such $P$ take the closed set $C_P$ of points of the cube whose contact plane lies in $P$. On $C_P$ one motion works for every point, so $|F(x)-F(y)|_2=|G(x)-G(y)|_2$. With sufficiently small $\varepsilon$ each $C_P$ has maximum-norm diameter below $1/8$.

Color these sets by $\dim P$, between $n+1$ and $q+1$. Every point has a unique smallest active plane $P(x)$ under inclusion. In particular it belongs to no other set with that plane's color. This gives a continuous weight system. Choose $a_P\in C_P$ and set $s_P(x)=\mathop{\mathrm{dist}}(x,C_P)$. Use
```math
w_P(x)=(1/8-\|a_P-x\|_\infty)_+
 \prod_{Q\ne P,\ \dim Q=\dim P}(s_Q(x)-s_P(x))_+ .
```
At each point $w_{P(x)}>0$, and two distinct planes of the same dimension cannot both have positive weights. The normalized weighted average of the anchors is close to the identity and uses at most $q-n+1\le n$ anchors at a time. Its image lies in a finite union of proper affine subspaces. The antipodal ball argument says the image contains an open cube, a contradiction. [ThinCover](../lean/Gromov/EqualMetrics/ThinCover.lean) proves this last step in homogeneous coordinates.

## Connection to the construction

In `Fine.Weights.result_local` a finite window represents both outputs with the same weights summing to one. For each possible active subset, `weight_live` and `Matches` give equal pairwise distances between the two lists of active centers. By translating the first centers to zero and comparing Gram matrices, the correspondence extends to a Euclidean motion. This motion carries one weighted sum to the other even for signed weights. Finitely many windows cover a compact disk. Thus the finite list condition appears intrinsic to this construction.

The argument connecting specific folding code to this hypothesis is a mathematical observation. The Lean proof starts with the finite-motion condition. See [the smooth jet test and the surface result](normal_planes.md) for what can be proved without a finite list.
