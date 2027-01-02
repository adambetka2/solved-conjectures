# Tests on slices and vertices

These are numerical diagnostics. No output from these programs is used as a proof.

```sh
d=yang-mills/proofs/square-gap/experiments
for i in loop_moments slice_variance diagonal_star
do
  clang++ -O3 -mcpu=native -ffast-math -std=c++20 -Wall -Wextra -Iyang-mills/ymcore/include -framework Accelerate "$d/$i.cpp" -o "/tmp/$i"
done
/tmp/loop_moments 128000 6 0 .625 .87 .9 1.1 1.3 1.5 1.7 2 2.2
/tmp/slice_variance 6 64000 6 1.5 0 1.5 3
/tmp/diagonal_star 30 1 .87 1.5
```

## Electric modes of length four

[The loop program](../experiments/loop_moments.cpp) runs independent heat bath chains on the $4^3$ spatial section with density proportional to $\exp(\beta\sum_p\tau(U_p))$. Write $\pi$ for this law and $u=I_2(\beta)/I_1(\beta)$, with $u=0$ at zero. The test retains the constant and the 240 fundamental loops of length four. There are 192 elementary faces and 48 winding loops. Write $\chi$ for the column of ordinary traces on these loops, $m=E_\pi\chi$, $H=E_\pi\chi\chi^t$ and $B=H-mm^t$. The trial kernel in this truncation is $1+u^4\chi(x)^t\chi(y)$. Its mean is $A=1+u^4 m^t m$. Centering with respect to the constant in $L^2(\pi)$ gives $u^4(\chi(x)-m)^t(\chi(y)-m)$. The two columns below compare $(u^4/A)^3\mathrm{Tr}(H^3)$ with $(u^4/A)^3\mathrm{Tr}(B^3)$. The former also omits the constant mode.

| $\beta$ | $u$ | $E_\pi\tau(U_p)$ | $A$ | $\mathrm{Tr}(B^3)$ | Uncentered | Centered |
|---:|---:|---:|---:|---:|---:|---:|
| 0 | 0 | 0.000005 | 1 | 241.32 | 0 | 0 |
| 0.625 | 0.15377 | 0.15368 | 1.0101 | 215.54 | 0.00000122 | 0.000000037 |
| 0.870 | 0.21095 | 0.21187 | 1.0683 | 194.77 | 0.000284 | 0.00000124 |
| 1.1 | 0.26211 | 0.26424 | 1.2531 | 173.11 | 0.00867 | 0.00000925 |
| 1.5 | 0.34414 | 0.35215 | 2.3359 | 135.14 | 0.19213 | 0.00002926 |
| 2.2 | 0.46448 | 0.49327 | 9.6974 | 86.24 | 0.73020 | 0.00000954 |

The code uses lattice symmetry to pool the face means and center symmetry to set the winding means to zero. Each chain discards 160 sweeps. Rank updates use batches of 256 measurements and the Accelerate symmetric matrix routine. Powers of a sample covariance are biased even for independent samples. At zero the exact trace of the cube is 240. Both numerator and denominator omit modes, including products of disjoint loops. The last column alone does not bound the [cubic moment](cubic_moment.md) at any positive coupling.

## Response to a pinning field

[The slice program](../experiments/slice_variance.cpp) adds a term $h\sum_e d_e\mathop{\mathrm{Re}}(U_e)$ to the exponent, with $d_e=1$ or $d_{x,j}=(-1)^{\sum_{k< j}x_k}$. The second choice has negative sign around every face. The staggered statistic takes the variance per link of each imaginary component of $\sum_{x,j}(-1)^{\sum x_k} c_j d_{x,j}U_{x,j}$, averaged over the three components, with $c=(1,1,-2)/\sqrt{2}$. At $\beta=1.5$ on $6^3$ with $h=3$ this gives 0.0745 and 0.3875 respectively. The second value exceeds $1/(2\beta)$ in this sample, a warning for a proposed uniform linear response argument. Both samplers use [the same neighbor table](../experiments/spatial_slice.hpp) and the existing SU(2) generator.

## Local pairing sum

[The vertex program](../experiments/diagonal_star.cpp) tests a majorant for four outgoing links. Assign six nonnegative integers $n_{ij}$ on $K_4$ with sum at most 30 and give each edge weight $(n+1)I_{n+1}(\beta)/(2^n I_1(\beta))$. For each port the incoming multiplicity $m_i$ and its three incident integers form four classes. For total size $2d$ multiply by $2^d/(d+1)!$ times the number of pairings of distinguishable objects from different classes. Odd total size has zero weight. The program memoizes these numbers and uses parity in the loop bounds. Excluding the all-zero edge assignment, the sums for $m=0000,1100,1111$ are $0.0442,0.3360,0.2437$ at 0.87 and $0.2224,0.8315,1.0621$ at 1.5. A direct estimate by one per incoming pattern therefore looks inadequate at 1.5.
