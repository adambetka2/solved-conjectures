# A test on two boxes gives the gap of SU(2) lattice gauge theory

The question is whether four-dimensional lattice Yang–Mills theory with gauge group SU(2) and the Wilson action has a spectral gap uniform in the volume. This folder reduces the question at a coupling $\beta$ to one inequality between the partition functions of two periodic boxes. The inequality is not proved here at any explicit $\beta>0$, so this folder does not extend the proved range $\beta\le3/5$ of the [square gap](../square-gap/).

Let $Z_\beta(n)$ be the integral of $\exp(\beta\sum_p\tfrac12\mathop{\mathrm{tr}}U_p)$ over Haar measure on the links of the periodic $n\times n\times n\times n$ lattice, where every plaquette is counted once, and
```math
\Delta_n(\beta)=16\log Z_\beta(n)-\log Z_\beta(2n).
```

Let $T_\beta$ be the transfer operator of this weight on the gauge invariant functions in $L^2$ of the links of $(\mathbb Z/N)^3$. It is symmetric and nonnegative. Let $\Omega$ be its positive unit eigenvector and $\lambda_0>0$ the eigenvalue of $\Omega$.

**Theorem.** Let $\beta\ge0$, $a>0$ and $n\ge3$. If $\Delta_n(\beta)\le1/70$, then for every $`N\ge3072\,n`$
```math
\big\|T_\beta/\lambda_0\ \text{restricted to}\ \Omega^\perp\big\|\le e^{-am},\qquad m=\frac{\log(125/98)}{1024\,n\,a}.
```
(`wilson_transferGap_of_cube`)

**Doubling.** If $\beta\ge0$, $n\ge3$ and $\Delta_n\le1/70$, then $`\Delta_{2n}\le69.3\,\Delta_n^2`$. (`cubeDefect_double`, for every table of partition functions with the trace formula and the symmetry of the axes; `wilsonTori` gives these for the Wilson weight)

## Proof

For a box with spatial sides $a,b,c$ write $Z(a,b,c,t)$ for the logarithm of the partition function with time extent $t$, and $f(a,b,c;t)=2Z(a,b,c,t)-Z(a,b,c,2t)$. The eigenvalue ratios $r_i\in[0,1]$ of the transfer operator give $Z(a,b,c,t)=tc+\theta(t)$ with $e^{\theta(t)}=1+\sum_ir_i^t$.

**Step 1. One direction.** Let $y=e^{\theta(t)}-1$ and $v=e^{f(t)}-1$. Since $\sum r_i^{2t}\le y^2$, we have $(1+v)(1+y^2)\ge(1+y)^2$, so $2y\le v(1+y^2)$. Also $y\le v$. Hence
```math
0\le f(2t)\le2\theta(2t)\le2y^2\le\tfrac12v^2(1+v^2)^2 .
```
(`fold_double`)

**Step 2. Four directions.** $\Delta_n$ is the sum of $8f(n,n,n;n)$, $4f(2n,n,n;n)$, $2f(2n,2n,n;n)$ and $z=f(2n,2n,2n;n)$, all nonnegative, so $z\le\Delta_n$. (`cubeDefect_eq`, `fold_le_cubeDefect`) Put $m=2n$. Doubling a spatial side at most doubles $f$, up to a term already bounded:
```math
f(2m,m,m;n)\le2f(m,m,m;n)+f(m,m,m;m),
```
and in the same way for the other sides. With Step 1 the four parts of $\Delta_{2n}$ are at most $0.51z^2$, $2.08z^2$, $8.74z^2$ and $39.26z^2$, with weights 8, 4, 2 and 1. (`cubeDefect_double`)

**Step 3. Iteration.** By induction $`69.3\,\Delta_{2^kn}\le0.99^{2^k}`$. (`cubeDefect_iterate`)

**Step 4. The gap.** The defect $2Z(3t,3t,3t,t)-Z(3t,3t,3t,2t)$ is at most $54\Delta_t$. (`defect_le_cubeDefect`) For $t=1024n$ it is below $1/1000$, and the known defect criterion gives the gap. $\qquad\blacksquare$ (`defect_small_of_cube`, `wilson_transferGap_of_defect`)

## Limits

- The inequality is a condition on $4n^4$ links and on the box of twice the side. Simulations put $\Delta_3$ far above $1/70$ at $\beta=2$ and $\Delta_4$ far above it at $\beta=2.2$. ([gap routes](../../docs/gap_routes.md))
- No method is known here to prove the inequality at a $\beta$ above $3/5$.

## Other work

[Francescato](https://hexagonmath.org/2612.00919v2) uses doubling of this kind for SU(2) in three dimensions, with numerical bounds for the starting box that are hypotheses there. The four-dimensional statement above was worked out and proved separately. The repository already had a doubling criterion with threshold $1/1000$ on boxes of sides $3t,3t,3t,t$ ([thermal box](../../quantum/lean/Gromov/Quantum/Thermal.lean)).

## Lean

| File | Content |
|---|---|
| [CubeDoubling.lean](lean/CubeDoubling.lean) | All statements above |
