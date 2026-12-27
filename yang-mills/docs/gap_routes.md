# Two routes to a gap at β between 2 and 2.25

Only the threshold in the second section is proved. The proved range of the volume-uniform gap for 4D SU(2) is still $0\le\beta\le3/5$ ([square gap](../proofs/square-gap/PROOF.md)). The numbers below are simulations or floating-point calculations of 25 December 2026.

## Layers

Freeze every second time slice. The other slices are separate 3D systems in which every link feels a pin of size at most $2\beta$. A bound for the layer that holds for every frozen field needs these systems to have short range for every pin.

- **Limit of the route.** Take pins $\pm2\beta$ that frustrate every plaquette. They leave a global SU(2) symmetry. In the simulation it is unbroken at $\beta\le3$ and broken at $\beta=3.5$: the largest mode per site is 0.295, 0.258, 0.243 for sides 4, 8, 12. So a bound for every frozen field is not expected to hold at large β. Rough frozen fields have to be treated as rare there.
- **Target window.** For the same family of pins the largest mode does not grow with the side at $\beta\le2.5$. This is one family of pins, not a search over all of them.
- **What fails.** No proof of the layer bound near $\beta=2$ is known to us. With cells of one plaquette the layer needs a loss below $1/4$. The [computed loss](../data/square_gap.txt) passes $1/4$ near $\beta=1.1$ by extrapolation, and larger cells depend on too many outside fields for a table like the one of the square gap.

Data: [pinned_slice.txt](../data/pinned_slice.txt). Script: [pinned_slice.py](../experiments/pinned_slice.py).

## Doubling a box

Let $\Delta(n)=16\log Z(n^4)-\log Z((2n)^4)$. [Francescato](https://hexagonmath.org/2612.00919v2) uses the three-dimensional version of a map that bounds $\Delta(2n)$ by $\Delta(n)$. That paper describes itself as mainly AI-generated, and its numerical certificates are assumptions there. We did not check it.

- **Threshold.** In four dimensions $\Delta(n)\le1/70$ with $n\ge3$ is enough for a gap uniform in the volume. This is proved ([cube doubling](../proofs/cube-doubling/PROOF.md)).
- **Size of the box.** The simulated part of $\Delta(n)$ above $\beta=0.8$ is

  | β | n = 3 | n = 4 |
  |---|---|---|
  | 2.0 | 7.9 ± 0.3 | 1.0 ± 0.9 |
  | 2.1 | 17.8 ± 0.4 | 3.3 ± 0.9 |
  | 2.2 | 31.8 ± 0.4 | 12.1 ± 1.0 |

  Side 3 fails at $\beta=2$ and side 4 fails at $\beta=2.2$. The error for side 4 at $\beta=2$ is too large to decide.
- **What fails.** The start of the induction. It needs $\log Z$ of a box with at least 1024 links, and of its double, to an accuracy of about 0.01, inside Lean. We have no method for that.

Data: [cube_defect.txt](../data/cube_defect.txt). Program: [thermal_defect.c](../experiments/thermal_defect.c).
