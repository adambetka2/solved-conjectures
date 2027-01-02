# The finite-group Dirac index

## Interpretation

[Botvinnik, Gilkey and Stolz, (1.1) and pp. 375–377](https://projecteuclid.org/journals/journal-of-differential-geometry/volume-46/issue-3/The-Gromov-Lawson-Rosenberg-conjecture-for-groups-with-periodic-cohomology/10.4310/jdg/1214459973.pdf#page=2) identify the finite-group obstruction with the real equivariant Dirac index on the universal cover. The [Lean statement](../lean/FiniteGLR/Statement.lean) uses the graded real Clifford description of this index. The identification with assembly in real operator $K$-theory and metric independence of the index are outside the Lean development. The kernel is defined from the differential equation for each chosen metric. There is no abstract index function with a stipulated value.

A spin atlas gives local orthonormal frames $E_i$ and smooth transition lifts $s_{ij}$ with $s_{ij}s_{jk}=s_{ik}$ and $c(v)s_{ij}=s_{ij}c(w)$ exactly when $E_iv=E_jw$. The quadratic form is $-\sum v_i^2$. The spin connection in direction $E_a$ has coefficient $\frac14\sum_{b,d}\langle\nabla_{E_a}E_b,E_d\rangle c_b c_d$. Section values in the real Clifford algebra transform by left multiplication, with grading by involution and right multiplication by Clifford generators. The group acts on sections by inverse deck pullback. Section values outside an assigned patch are set to zero solely to encode partial functions. Smoothness and the equation are tested with all real linear functionals on every local lift.

A kernel model consists of a finite-dimensional graded equivariant module $A$ and an injective linear map onto **all** smooth solutions, intertwining the three actions. Its zero condition is that some $B$ and $A\oplus B$ both admit an extra generator. At the level of graded modules this is the usual vanishing in the cokernel of restriction. Indeed if
```math
 A\oplus\mathop{\mathrm{res}} F\oplus C \cong \mathop{\mathrm{res}} E\oplus C,
```
add $C'$ with the same group action, opposite grading and negated generators. On $C\oplus C'$ the operator $(v,w)\mapsto(-w,v)$ is an extra generator. Take $B=\mathop{\mathrm{res}} F\oplus C\oplus C'$. The reverse implication follows by subtraction. This explanation of the cokernel convention is mathematical background. The formal proof in dimension five supplies an extra generator directly.

## Finite dimensionality

[`SpinAtlas.finite_samples`](../lean/FiniteGLR/KernelSamples.lean) gives a finite set of points of the cover where evaluation is injective on harmonic spinors. Here is the proof structure.

1. [Spin norms](../lean/FiniteGLR/SpinNorm.lean) give a finite-dimensional Clifford fibre with inner product invariant under spin transition maps. [Local coordinates](../lean/FiniteGLR/ChartDirac.lean) turn the equation into $`\sum c_a\,du(F_a)+Bu=0`$ with smooth coefficients.
2. [Squaring](../lean/FiniteGLR/DiracSquare.lean) gives $Lu=T(x)(u,du)$, where $Lu=\sum_a D^2u(F_a,F_a)$, with the derivatives of the frame in $T$. [Differentiating](../lean/FiniteGLR/GradientForm.lean) and [compactness of normalized jets](../lean/FiniteGLR/JetBound.lean) give [`Elliptic.bernstein`](../lean/FiniteGLR/GradientBound.lean). For a cutoff $\chi$ and $D=\sum_i|\partial_i u|^2$ it bounds $D$ by $L(\chi^2D+A|u|^2)+C|u|^2$.
3. At an interior maximum the $L$ term is nonpositive. This controls first derivatives on a smaller ball by the supremum of the solution. A solution vanishing at the center cannot attain its positive global maximum norm on a still smaller neighborhood. These neighborhoods are independent of the solution. Choose finitely many covering the compact space. If the solution vanishes at all their centers, it is zero.
4. [`SpinAtlas.kernelModel_iff`](../lean/FiniteGLR/KernelAction.lean) transports the actual actions on this finite-dimensional space to coordinates. [`finite_cover_compact`](../lean/FiniteGLR/FiniteCover.lean) proves compactness for the universal cover with finite deck group using transitivity on fibres.

Compare the classical finite-dimensionality theorem in [Dai, Dirac operators and index theory](https://web.math.ucsb.edu/~dai/book.pdf#page=63).

## The algebra in dimension five

Let $\epsilon$ denote grading. Form the multiset $\mathcal S$ of both signs of group matrices times ordered subwords of $\epsilon,c_0,\dots,c_4$, retaining multiplicities. It is invariant under left and right multiplication by these operators. The squaring map on an odd-order group is a permutation, even for a nonabelian group. Sum the signed square contributions of the Clifford words by parity. [`SpinModule.five_square_trace`](../lean/FiniteGLR/CliffordWords.lean) gives
```math
  \sum_{T\in\mathcal S} \mathop{\mathrm{tr}}(T^2)=-16\,|G|\dim V^G.
```
With the averaged inner product, [`skewAverage`](../lean/FiniteGLR/SkewAverage.lean) sends $z$ to $\sum_T (\langle z,Tx\rangle Ty-\langle z,Ty\rangle Tx)$. This is skew and commutes with the whole action. Sum its matrix coefficients with $x=e_i,y=e_j,z=e_i$ against $e_j$. The sum is $\sum_T(\mathop{\mathrm{tr}} T)^2-\sum_T\mathop{\mathrm{tr}}(T^2)>0$ for $V\ne0$, since the identity occurs.

Thus a nonzero such skew map exists. Normalize on a negative eigenspace of its square and recurse on the invariant orthogonal complement. [`SpinModule.five_complex`](../lean/FiniteGLR/CliffordStructure.lean) gives a commuting complex structure $J$. The product $D=\epsilon c_0\cdots c_4$ squares to $+1$ and anticommutes with the six factors, so $JD$ is the [extra generator](../lean/FiniteGLR/CliffordIndex.lean). This proves [`odd_five_index`](../lean/FiniteGLR/FiniteCover.lean) in the [locked model](../lean/FiniteGLR/KernelStatement.lean). A zero class does not assert that the kernel itself vanishes.

## Statement fingerprints

* `Statement.lean` SHA-256 `40b8708c7ccb11a5ba90cdfb7c3ba06dad27e38865e05243f872a57e7b919b88`
* `KernelStatement.lean` SHA-256 `59c81d22ff6141d88283d62e42896eb1b4b70f918cd35adbe17322d19c718eaf`
