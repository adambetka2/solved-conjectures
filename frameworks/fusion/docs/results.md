# What the formalization establishes

The [paper](fusion_paper.md) uses one chain of results. The [index](theorems.md) includes all 155 named propositions proved through the aggregate import, including intermediate constructions and estimates. Counting these propositions does not measure novelty.

## Magnetic correction

[Localized power](../lean/Fusion/Transport/Resolution.lean) bounds the error in transferring an incident label weight to the sum of exit measures. [Peak transfer](../lean/Fusion/Geometry/Peak.lean) also controls where the power lands. The lower bound needs power on one particular face. Conservation of the total would be insufficient.

[Critical current](../lean/Fusion/Geometry/Current.lean) converts those estimates to the exact criterion in equation (2). [Coil design](../lean/Fusion/Geometry/CoilDesign.lean) realizes a strict ordering of four observation costs within a constructed family. A shared bias in a scan is material to the comparison. Neither result assigns a current in amperes.

Two variations use the paper's notation.

- [Moving choice](../lean/Fusion/Geometry/MovingChoice.lean) retains the threshold for the specified drift class with the stronger scale restriction $C(a_0+R\zeta)\le h$. This does not allow fixed positive $\zeta$ down to arbitrarily small windows.
- [Continuous sweep](../lean/Fusion/Geometry/SweepPower.lean) requires $I-U+|t|>f$, with equality allowed for $p>0$. A continuous correction over the entire offset interval cannot jump between the two safe regions. A constant command suffices when feasible. Continuity here concerns a family of steady problems.

## Additional results with different observations

**One pilot measurement.** In [FinitePilotTarget](../lean/Fusion/Geometry/FinitePilot.lean#L62), $\beta\in[40,50]$ is a dimensionless speed. For eligible rigs, $|\omega|\le1/2$ and a pilot right-end fraction observed within $1/5000$, the prescribed command satisfies $|j|\le1/2$ and $|\omega+j|\le3/16$. For every admitted production record the end fractions obey

```math
 q_R\le b_*+1/(16\beta),\qquad q_L\le1-b_*+1/(16\beta)
```

where $`b_*`$ is the model baseline. Each fixed command fails a cap for some $\omega=\pm1/2$. The theorem supplies nominal records and bounds on the steady temperature profile. These caps are relative to the chosen baseline. [Physical assumptions](physical_relevance.md) discusses their scale.

**A scan of four exit measures.** In [ScanRiskTarget](../lean/Fusion/Geometry/ScanRisk.lean#L61) let $V$ be the infimum worst-case residual $|\omega+j|$ with $|j|\le I$ given a complete table for both polarities. Put $K_I(r)=\max(\Omega-I,\min(\Omega,r))$ and $s=\varepsilon a\sqrt\beta+\beta\rho$. Then

$$
 K_I(\zeta+b s)\le V\le K_I(C(\zeta+s)).
$$

The constants depend on the prescribed parameter box and drift allowance. The hypotheses include large $\beta$, $a\beta\ge l$, feed half-width in label space at most $a/\sqrt\beta$, $1/\beta\le\varepsilon\le\varepsilon_0$ and $\nu\le N\beta\varepsilon$. The upper bound is attainable with a finite adaptive sequence at positive polarity. The lower bound allows the complete table. It accounts for the requirement that the same positive measure generate all readings for each setting.

[AngularTableTarget](../lean/Fusion/Transport/AngularTable.lean) instead allows individual sine readings with error $\varepsilon+|p|\rho$. Such errors may be incompatible with a single image. [FoldSignalTarget](../lean/Fusion/Transport/FoldSignal.lean) gives a response estimate for a selected frequency in a band. Neither statement establishes the scan rate for an arbitrary wide source.

**Thermometer placement.** [ThermometerTarget](../lean/Fusion/Geometry/Thermometer.lean#L33) treats a prescribed pair of steady profiles. For $n>0$ predetermined addresses and placement error $h_e$, write $a$ for the optic thickness and set $\sigma=a/\sqrt\beta$ and $D_n=R(r/n+h_e)$. The best guaranteed single-address contrast has order

$$
 \frac{\sigma^2}{\sigma+w\sqrt{\sigma+D_n}}.
$$

One array guarantees a witness address for every permitted command. For any array there is a command and an allowed placement where all contrasts are bounded above on the same scale. The statement assumes the specified speed, width and ratio restrictions, including $\gamma\ge K\beta$ for a sufficiently large $K$, $1024Rr\le w^2$ and $1024Rh_e\le w^2$. It does not bound inference from the full vector of temperatures.

## Reproduction

From the repository root, build the aggregate and ask Lean which axioms are used by the conjunction of all indexed proofs. Pairing adjacent proofs keeps the term shallow. The explicit @ also retains implicit parameters.

~~~sh
lake build Fusion
python3 - <<'PYTHON' | lake env lean --stdin
from pathlib import Path
import re
index = Path("fusion/docs/theorems.md").read_text()
xs = ["@" + n for n in re.findall(r"^\| \[(Fusion\.[\w.]+)\]", index, re.M)]
assert len(xs) == len(set(xs)) == 155
while len(xs) > 1:
    pairs = [f"(And.intro {x} {y})" for x, y in zip(xs[::2], xs[1::2])]
    xs = pairs + (xs[-1:] if len(xs) % 2 else [])
print("import Fusion\nset_option maxHeartbeats 0\nset_option maxRecDepth 8192")
print("def allIndexed :=", xs[0])
print("#print axioms allIndexed")
PYTHON
~~~

Check for errors and any axiom outside the set consisting of propext, Classical.choice and Quot.sound. This checks dependencies in the imported build. It cannot certify the physical assumptions or the literature comparison.
