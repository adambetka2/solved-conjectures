# Integrating connected plaquettes

## Statement fixed 26 December 2026

Use the [Wilson excess](../../surface-gap/lean/SurfaceGap.lean) $f_b(U_p)=\exp(b\tau(U_p))/Z(b)-1$ with $Z(b)$ the single-link Haar integral of the numerator and $m(b)$ its logarithmic derivative. For a finite set $X$ of plaquettes in any periodic $L^3\times T$ lattice with $L,T\ge2$ write $w_b(X)$ for the Haar integral of the product of their excesses.

- If some link belongs to precisely one face of $X$, prove $w_b(X)=0$ for every real $b$.
- Join two plaquettes when they share a link incident to precisely those two faces of $X$. If this graph is connected, $n=|X|\ge2$ and $b\ge0$, prove
```math
|w_b(X)|\le \left(\frac{Z(2b)}{Z(b)^2}-1\right)m(b)^{n-2}.
```

The [statements](../lean/SquareGap/Range/SurfaceWeights.lean) do not assume any upper bound on the number of faces or any embedding of a topological sphere. The second includes supports with high multiplicity links whenever there remain enough links of multiplicity two. The problem in applying the [surface expansion](../../surface-gap/PROOF.md) is the infinite sum of weights. A uniform estimate on individual weights replaces one of its analytic inputs. The proposal is to integrate a spanning tree exactly and to bound the remaining integral by the supremum of a power of a convolution kernel. No priority claim is intended for integration along a tree.

## Derivation

Let $`K_b(x,y)=\exp(b\,x\cdot y)/Z(b)-1`$ on unit quaternions, and $P_b$ be averaging against $1+K_b$. Reflection in the bisecting hyperplane of $x$ and $y$ exchanges the two densities. Pair each point with its reflection. On the half-sphere closer to $x$, a function of chordal Lipschitz constant $c$ changes across each pair by at most $c$ times the change in the linear coordinate normal to the hyperplane. This coordinate is an eigenfunction of $P_b$ with eigenvalue $m(b)$. Consequently [average_lip](../lean/SquareGap/Range/LinkContraction.lean) bounds the Lipschitz constant after averaging by $`c\,m(b)`$.

Write $K_b^j$ for convolution powers, $j\ge1$. For $b>0$, set $r=m(b)^2$ and $`a_n=\int K_b^{n+1}(x,u)^2\,du`$. By symmetry and the convolution identity,
```math
a_{n+2}-2r a_{n+1}+r^2 a_n
=\int\bigl(K_b^{n+3}(x,u)-r K_b^{n+1}(x,u)\bigr)^2\,du\ge0.
```
Thus $a_n/r^n$ is convex. It is bounded above because $a_n=K_b^{2n+2}(x,x)$ and the iterated Lipschitz estimate controls this mean-zero kernel. Hence the sequence is decreasing. Using the integral of a square once more gives [chain_power](../lean/SquareGap/Range/KernelChain.lean),
```math
|K_b^{n+2}(x,y)|\le a_0\,m(b)^n,\qquad
a_0=Z(2b)/Z(b)^2-1 .
```

At each step choose an unused face meeting the integrated set along a link incident to just two faces. Dependence of either holonomy on that link is by [left and right multiplication and inversion](../lean/SquareGap/Range/LinkFrames.lean). These maps preserve the dot product and Haar measure. Integrating the link gives the next convolution power with one argument a new holonomy. Its dependence on any link still appearing only once has the same form. This induction proves [merge_tree](../lean/SquareGap/Range/FaceJoining.lean), including a spectator factor invariant in the links used for the integration. A link used by only one plaquette gives the integral of the centered kernel and vanishes directly. At $b=0$ every excess is zero.

In the namespace `Results.YMSquareBound.Range.Sheet`, [surface_estimate and boundary_zero](../lean/SquareGap/Range/FaceJoining.lean) compiled with propext, Classical.choice and Quot.sound. Their statements passed an independent audit. These bounds on individual surfaces do not bound their sum.
