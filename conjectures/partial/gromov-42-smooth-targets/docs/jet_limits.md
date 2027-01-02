# Taylor limits at a symbol rank jump

[Gromov, item 42, pp. 41–42](https://www.ihes.fr/~gromov/wp-content/uploads/2018/08/nash-copy-Oct9.pdf#page=42) asks for generic infinitesimal invertibility of metric induction for arbitrary smooth target metrics when $q>s_n=n(n+1)/2$. The [locked statement](../../gromov-42-curved-targets/lean/Gromov/Curved/Statement.lean) asks for a finite differential right inverse on a strong Whitney open dense set. The [existing reduction](lifting_estimates.md#theorem-3) leaves $n\ge 3(q-s_n+3)$, starting with $12\to79$. The result below is partial. It gives no additional dimension pair.

## What a failure would imply

Use [Degeneration.Joint](../../gromov-42-curved-targets/lean/Gromov/Curved/Degeneration/Joint.lean) and write $r=q-s_n$. In the namespace `Gromov.CurvedNonlinear.Specialization`, [failure](../lean/Gromov/CurvedNonlinear/Remaining/SymbolJump.lean) gives the following alternative for $n>0$, $q>s_n$ and failure of `Case42 n q`.

* A stationary point has nullity $k\ge2$ with $k(r+k)\le n-1$. This branch is unchanged.
* A moving point has nullities $0< k_0< k$ with $k(r+k)\le n$. All the original moving conditions hold together with the compatible limits below.

At $12\to79$ the bounds allow stationary $k=2$ and moving $(k_0,k)=(1,2),(1,3),(2,3)$. These are possibilities from the inequalities alone.

Let $M$ be the adapter's symbol matrix, $\varphi$ the generic evaluation into $L$, and $\psi$ the special evaluation. One valuation subring $V\subset L$ with residue field $l$ and one integral factorization of $\varphi$ work throughout. Its residue evaluation $\bar\varphi$ has the same kernel as $\psi$. There is no identification of the two target fields.

For any finite commuting family of rational derivations take the Taylor series at $\varphi$ of every row of $M$, multiply by every monomial, and restrict the coefficients to a finite set $E$ of multi-indices. Let $A_E$ be their $L$-linear span. Scale each coefficient of degree $d$ by $t^d$ and take [saturated reduction](saturated_reduction.md), denoted by $S$. The result is eventually a fixed space $B_E$. Here “eventually” means for every nonzero $t\in sV$ for some nonzero $s\in V$. The threshold can depend on the derivations and $E$.

The spaces restrict onto each other under degree cutoffs. For $0\in E$ they are proper. At every cutoff the dimension of the projected space equals that of the corresponding projection of $A_E$. For constant coefficients one has
```math
\mathop{\mathrm{row}}(\bar\varphi M)\ \subsetneq\
\pi_0 B_E=S(\mathop{\mathrm{row}}(\varphi M)),\qquad
\dim_l \pi_0 B_E-\mathop{\mathrm{rank}}(\bar\varphi M)=k-k_0 .
```
Thus the independent new rows occur at degree zero compared with direct specialization. The rank equals the generic rank. This last distinction prevents repeatedly counting the same gain.

## Why the limits agree

1. [JetScaling](../lean/Gromov/CurvedNonlinear/Remaining/JetScaling.lean) chooses a pivot at the lowest active degree and normalizes its entire degree layer. A common denominator controls the finitely many higher coefficients. After scaling, divide by the pivot degree's power of $t$. Eliminate the pivot and recurse on a space of smaller dimension. Doing this for the finitely many distinct degree cuts gives `jet_ranks`.
2. [JetLimit](../lean/Gromov/CurvedNonlinear/Remaining/JetLimit.lean) takes one further factor with zero residue. The normalized pivot row now has a fixed residue. Its pivot kernel stabilizes by induction. These determine the whole space. Projection of an integral lift gives one inclusion under truncation, and equality of projected ranks gives the other. Two thresholds have a common nonzero multiple. This proves compatibility without any uniform threshold over all orders.
3. [SymbolJump](../lean/Gromov/CurvedNonlinear/Remaining/SymbolJump.lean) applies this to the actual adapter. The strict containment of base primes supplies a nonzero factor of zero residue. The constant projection of the Taylor span is the generic row space because shifted terms have zero constant coefficient. The determinant charts compare nullities across fields. Rank-nullity gives the difference above, and $k_0>0$ keeps the quotient nonzero.

## Where the first-order argument breaks

Write $N(x,y)=(0,x)$ for multiplication by the first-order parameter. The proposed scaling uses weights $d_i$ and $d_i+2$. For a finite relation space $A$ satisfying $NA=A\cap\ker N$, `scaled_shift` proves that exactness survives sufficiently small scales under this additional condition. Whenever the horizontal part of a relation vanishes in degrees below $m$, one can keep its horizontal part and choose a vertical part vanishing at every $i$ with $d_i+2\le m$.

[ShiftLoss](../lean/Gromov/CurvedNonlinear/Remaining/ShiftLoss.lean) shows why the extra work is needed. Take $m>2$, $n\ge 2m$, and two arrays $x,y$ of length $n$ indexed from zero. Impose
```math
x_i=0,\qquad y_i=x_{i+m}\quad(0\le i< m).
```
These are the coefficient conditions suggested by the truncated relation $z^m+\hbar$ with $\hbar^2=0$. Lean works directly with the arrays. The space is exact before scaling (`relation_exact`). After scaling every integral pair satisfies $x'_m=t^{m-2}y'_0$, so $x'_m$ has zero residue at any nonzero scale with zero residue. The pure vertical vector at $m$ survives. It belongs to the kernel and cannot belong to the image (`relation_loss`). The example concerns the scaling step only.

## Remaining proof obligations

On the moving branch one would need to turn the extra residue rows into equations usable by [Coisotropic.exclude](../../gromov-42-curved-targets/lean/Gromov/Curved/Coisotropic/Exclusion.lean). In particular a nonzero kernel vector must satisfy the derivative condition `Tangent` for a compatible ideal, with the fixed budget. Dividing by a vanishing scalar inside a valued field does not produce a low-order polynomial syzygy over the original ring. The current proof gives neither that derivative condition nor a second strict increase.

On the stationary branch the next test is to construct exact finite relation spaces from the actual deformed symbol at the nonzero covector, then establish the lifting condition above or obtain exactness by another argument. The example rules out inferring it from exactness before scaling alone.

Build with `lake build +Gromov.CurvedNonlinear`.
