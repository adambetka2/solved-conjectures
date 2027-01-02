# Higher codimension and surfaces

[Gromov, question 78 on page 69](https://www.ihes.fr/~gromov/wp-content/uploads/2018/08/nash-copy-Oct9.pdf#page=69) asks about equal metrics. See [the source and search discussion](normal_motions.md) for the distinction between equal pullbacks and positive definite metrics. The common metric varies with the approximating pair. The arguments here require immersions.

Write $q=n+p$. The smooth classification tested in [PlaneTarget](../lean/Gromov/EqualMetrics/PlaneTarget.lean) asks whether universal fine approximation holds exactly for $q\ge2n$ when $k\ge2$. The positive direction already has a proof. For necessity, test the coordinate inclusion and zero on the closed unit cube of $\mathbb R^n$. In the actual test only the first $n$ coordinates of $F$ are prescribed. We use maximum norms for approximation and Euclidean dot products for metric tensors.

[RadicalTarget](../lean/Gromov/EqualMetrics/RadicalTarget.lean) and [SurfaceTarget](../lean/Gromov/EqualMetrics/SurfaceTarget.lean) give the precise conclusions. In codimension two the new exclusion starts at $n=9$, and in codimension three it starts at $n=16$. The previous $C^2$ hypersurface result starts at $n=3$. The full classification remains open here.

## Paired slices

At $x$ put $Jv=(dF_xv,dG_xv)$ and $B(u,v)=(d^2F_x(u,v),d^2G_x(u,v))$. Write $`[\, ,\,]`$ for the split form on the product. Equality of the induced metrics, symmetry of second derivatives and the Gauss identity give

$$
[Jv,Jw]=[Jv,B(a,b)]=0,\qquad
[B(a,u),B(b,v)]=[B(b,u),B(a,v)].
$$

[PairedShapes](../lean/Gromov/EqualMetrics/PairedShapes.lean) derives these identities by differentiation. Choose $z$ maximizing the rank of $L(u,v)=Ju+B(z,v)$ and let $V$ be its range. Apply the repository's [Pencil.tangent](../../../../frameworks/methods/lean/Gromov/Pencil.lean) to the linear family $(c,z)\mapsto ((u,v)\mapsto cJu+B(z,v))$. A maximal slice can have $c=1$ because replacing $c$ by one can only increase the range. If $(u,v)\in\ker L$, then $B(a,v)\in V$ for every $a$. The identities above give orthogonality to $V$ as well. Hence $J(\mathbb R^n)$ and every such $B(a,v)$ lie in the radical $S=V\cap V^\perp$. This is the maximal slice argument for flat forms, related to [Dajczer and Jimenez, Lemma 11](https://arxiv.org/pdf/1904.10409#page=9). The proof in [PairedPencil](../lean/Gromov/EqualMetrics/PairedPencil.lean) keeps the tangential terms.

Put $b=G(x)$ and $r=\dim V-n$. Since $J$ is injective and $V$ is orthogonal to its range, $0\le r\le 2p$. For a vector $(t,b)$ orthogonal to $S$, the scalar bilinear form
```math
D(t,b)(u,v)=[(t,b),B(u,v)]
```
has rank at most $r$. Indeed its kernel contains the second projection of $\ker L$, a space of dimension $2n-\dim V$ since that projection is injective on the kernel.

## The cost of averaging

The first projection is injective on $S$ and preserves the lengths of its second components. Orthogonal projection therefore gives $|t|\le |b|$ with $(t,b)\perp S$. Let $P$ project onto the first projection of $S$. We have $\mathop{\mathrm{rank}}P+n+r\le 2q$. For any $w=(s,c)$ set
```math
R w=P(s-ct),\qquad w'=(s-Rw,c).
```
Then $(s-Rw,cb)$ is orthogonal to $S$. In particular its pairing with every $Jv$ vanishes and its scalar form has rank at most $r$. [NullProjection](../lean/Gromov/EqualMetrics/NullProjection.lean) constructs these witnesses. [RadicalGraph](../lean/Gromov/EqualMetrics/RadicalGraph.lean) retains just the bounded operator, its rank bound and these two conditions for all $w$. These requirements are closed, since matrix rank can drop in a limit. Bounded operators in finite dimensions give a compact space of witnesses. No continuity of the chosen $P$ is required.

At the same $x$, take all admissible shifts $s$ and one witness $(t,r,P)$ of largest $r$. Every $D(s,b)$ has rank at most $r$. On the span of $(s,1)$ the image under $R$ has dimension $d\le 2p-r$. In fact $v\mapsto\langle dF(v),Rw\rangle$ represents the tangential constraint on $w$, which has rank $n$ on the whole space and vanishes on that span. So at most $\mathop{\mathrm{rank}}P-n$ dimensions remain. Choose $d$ generators whose residuals form a basis. Every vector in the span is a linear combination of these generators plus a vector killed by $R$. The last vector equals its own $w'$ and also costs at most $r$ in rank. Consequently
```math
\mathop{\mathrm{rank}}D \le r(d+1)\le r(2p+1-r)\le p(p+1).
```
The last inequality uses integer $r$. The lifted span is closed, so this applies to the closed convex hull. See [RadicalRank](../lean/Gromov/EqualMetrics/RadicalRank.lean). A first bound using only the dimension of the affine normal fiber is $2p(p+1)$, proved separately in [PlaneObstruction](../lean/Gromov/EqualMetrics/PlaneObstruction.lean).

## The global argument

Assume the approximation errors are small enough that $`\|\pi F(x)-x\|_\infty<1/8`$ and $|G(x)|_2<1/8$, with $\pi$ the first $n$ coordinates. For each mesh size average shifts from nearby points continuously using a partition of unity. Their centers $\pi(F-t)$ are within $1/4$ of the identity on the cube. [BallImage](../lean/Gromov/EqualMetrics/BallImage.lean) supplies a preimage inside the cube for every point of the open cube of radius $1/4$. Compactness and convexity put a limit shift in the closed convex hull at the limiting base point. See [ShiftGraph](../lean/Gromov/EqualMetrics/ShiftGraph.lean).

Use the compact set of bounded shifts satisfying the tangential constraint
```math
C(x,t)(v)=\langle t,dF_xv\rangle-\langle G(x),dG_xv\rangle=0
```
and $\mathop{\mathrm{rank}}D(t,G(x))\le p(p+1)$. Its center image has interior. [CriticalImage](../lean/Gromov/EqualMetrics/CriticalImage.lean) proves that for smooth maps this forces the differential of the center map to be onto on the kernel of $dC$ somewhere on the compact set. This statement requires no regular value assumption on $C$. Its proof uses a minimal compact subset covering an open set, induction in level charts and Hausdorff dimension for the flat case.

For a variation $(u,s)$ with $dC(u,s)=0$ we have
```math
\langle dF_xu-s,dF_xv\rangle=D(t,G(x))(u,v).
```
The map pairing with $dF_x$ has kernel of dimension $p$. Thus the possible $dF_xu-s$ span at most $p+p(p+1)$ dimensions. Their projections must span $n$. This proves [`radical_exclusion`](../lean/Gromov/EqualMetrics/RadicalGraph.lean). Selecting the first two entries of a tuple proves [`radical_tuples`](../lean/Gromov/EqualMetrics/RadicalTuples.lean).

If first and second derivatives agree under the same pointwise orthogonal transformation, one can take $D=0$ at every point by transporting $G$ backwards. Averaging preserves zero. [JetAgreement](../lean/Gromov/EqualMetrics/JetAgreement.lean) then rules out approximation for every $p< n$. The [finite-motion proof](rigid_pieces.md) applies even at $C^1$.

## Surface curvature

For $n=2$, $q=3$, write $N$ for the unit normal of $G$. [`surface_curvature`](../lean/Gromov/EqualMetrics/SurfaceCurvature.lean) uses error $2^{-18}$. It concludes that $dN$ must be injective somewhere in the open unit square. This is a necessary condition. It does not exclude surfaces with nonzero curvature. For related background on a prescribed flat plane domain, see [developability of flat isometric immersions](https://arxiv.org/abs/2001.11000).

Suppose $dN$ is singular throughout the open square. If $dN=0$ on the central square of radius $1/8$, the normal is constant there. Otherwise some component $g$ of $N$ has nonzero derivative there. By [RegularLevel](../lean/Gromov/EqualMetrics/RegularLevel.lean) choose $a$ in this central square such that $g(a)$ is regular on the whole closed cube. At $a$ write $`dN=W\,dg`$. On the compact subset where $N=N(a)$ and $`dN=W\,dg`$, the same fixed vector $W$ works. Locally at each interior point this subset contains the level curve tangent to $\ker dg$. To prove it, [LevelMotion](../lean/Gromov/EqualMetrics/LevelMotion.lean) straightens $g$ and differentiates the translation invariance of $N$ along the straightened level.

Take a Euclidean unit tangent $e$ to $G$ at $a$ obtained from a nonzero vector in $\ker dN_a$. Symmetry of the second form gives $e\perp W$. Thus throughout the subset $e$ is tangent and its preimage by $dG$ lies in $\ker dN$. Maximize
```math
16\langle G,e\rangle-|\pi F|_2^2
```
there. [RulingHeight](../lean/Gromov/EqualMetrics/RulingHeight.lean) places any maximizer $x$ within $`\|x\|_\infty<2\|a\|_\infty+1/32`$. In the constant-normal case take $a=0$ and maximize on the closed central square of radius $1/16$. In both cases there is a curve through the maximizer along which the velocity of $G$ is $e$. Equality of the metrics forces the velocity of $F$ to have Euclidean length one. The derivative of the first term is 16 and the absolute derivative of the penalty is at most 8, contradicting maximality.

The calculation stops when $dN$ has rank two. There need not then be any nonzero vector in its kernel. The independent higher-dimensional obstruction stops at $n\le p(p+2)$ because the derivative estimate allows surjectivity there. Neither fact proves sufficiency below $2n$.

## Verification

The Lean library root is [EqualMetrics](../lean/Gromov/EqualMetrics.lean). The new [axiom audit](../lean/Gromov/EqualMetrics/PlaneAudit.lean) lists seven proof roots. A shared export of these and the three [hypersurface roots](../lean/Gromov/EqualMetrics/TupleObstruction.lean) contained 47,714 declarations. The Lean default and paranoid kernels, con-leche and con-ron accepted the export. The reported axioms were `propext`, `Classical.choice` and `Quot.sound`. Statement reviews compared the targets with the quantifiers in question 78 separately from the proof checks.
