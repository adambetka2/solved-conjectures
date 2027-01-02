# Compact blocking geometry

**Paper-level analytical results, not Lean-verified.** This note gives a compact geometric energy witness and exact coordinate substitution for static spatial blocking in three dimensions. It distinguishes raw physical energy from normalized excess energy after high-mode integration. It does not prove rare defect bounds for the full compact interacting QCD measure.

Let $F_p=\|U_p-I\|_F$ and $G_e=k^{-1}\|\Omega_x-U_e\Omega_yU_e^*\|_F$ for link $e:x\to y$, where $U_e,\Omega_x\in SU(N)$, $0<k\le1$, and the matrix norm is Frobenius. The physical gradient action has stiffness $\lambda=xk$. Blocking by a spatial pitch $M$ sends $k$ to $k/M$ and $\lambda$ to $\lambda/M$. Use compatible three-dimensional cubical periods, with local comparisons performed in consistent cover lifts.

## A direct compact map

Partition the lattice into $n^3$-site blocks and choose an independent uniform actual site $a_v$ in each block. Connect neighboring anchors by coordinate-order Manhattan paths, reverse paths for negative links, and use actual parallel transports as coarse links. The coarse holonomy is a full equal-weight projected mean of the constituent holonomies transported to its anchor along internal coordinate-order paths. Near the group use the polar projection with the local determinant-one correction, and otherwise select the actual anchor holonomy. More precisely, the mean is taken on the branch where the average squared constituent distance to the anchor holonomy is below a fixed small threshold; outside that branch use the anchor holonomy. This map is group-equivariant and measurable.

For an actual Manhattan path of length $O(n)$, a particular fine edge has inclusion probability at most $C/n^2$ since both its perpendicular coordinates are uniform components of anchors. The same holds for a path from the uniform anchor to an independently uniform constituent. Mixed-edge telescoping and Cauchy therefore give
$$
\mathbb E\|\Omega_{a_v}-U_P\Omega_{a_w}U_P^*\|^2
\le C k^2 n^{-1}\sum_{e\in\mathrm{patch}}G_e^2 .
$$
For each block its mean squared transported constituent distance to the anchor has the same expectation bound with that block's $G$ rows.

The closed path around a coarse plaquette has at most twelve axial segments. Sort it by axis using adjacent commutations of segments of different directions. Each swap is an actual rectangle tiled by elementary plaquettes and adds a product of conjugates of actual plaquette holonomies; after sorting, collinear paths cancel. There are a bounded number of swaps, total area $O(n^2)$. The perpendicular coordinate of each rectangle is one of the original uniform anchor coordinates (the order along each individual axis is unchanged). Thus a specified fine plaquette has expected multiplicity at most $C/n$. Product telescoping and Cauchy give
$$
\mathbb E (F'_p)^2\le Cn\sum_{q\in\mathrm{patch}(p)}F_q^2.
$$
The mixed counterpart including the full mean is $\mathbb E(G'_e)^2\le Cn\sum G_l^2$ with $k'=k/n$.

For a fixed smooth class potential $V(\Omega)$, writing transported constituents $H_i$ in the actual anchor frame, Taylor-expand the extension $V\circ P$ of the class function near the group. The terms linear in $H_i-\Omega_{a_v}$ cancel between the full matrix average and the average of the constituents. A uniform quadratic remainder also covers individual distant constituents by compactness, and the fallback branch is bounded by the mean squared spread since that spread is then bounded below. Hence
$$
\mathbb E\left|n^3 V(\Omega'_v)-\sum_{i\in v}V(\Omega_i)\right|
\le C n^2 k^2\sum_{e\in v}G_e^2 .
$$
The same estimates hold simultaneously with a fixed factor by Markov's inequality and the finite symmetric local lemma: each event depends on at most four block anchors and has bounded dependency degree. Sum over bounded-incidence patches. The resulting coarse gradient action $\lambda/n$ times the coarse squared rows is bounded by $C$ times the raw gradient action. At density $k^{-3}$ the potential sewing error is at most $C/(x(k/n)^2)$ of the raw gradient action. Conditioning the anchor choices on successful events costs a factor at most $(1-a)^{-|E|}$ for the events in a fixed dependency component, if the local-lemma parameter is $a$. It cannot be treated as independent across a connected component or discarded from subsequent conditional integrals.

## A fixed-connector obstruction

The preceding direct-depth estimate is false for a direct, arbitrarily large uniform same-offset polar gauge map with deterministic axial internal connectors. Here is an explicit example in the diagonal $SU(2)$ subgroup of $SU(N)$. Let $n=2m+1$ and choose four $n^3$ blocks around a coarse $yz$-plaquette, with local coordinates $(j,y,z)\in[-m,m]^3$ and root zero. Put $U_y=U_z=I$, $\Omega=I$, and
$$
U_x(j,y,z)=\operatorname{diag}(e^{ia_x},e^{-ia_x},1,\ldots),\quad
a_x=t_v(X_{j+1}-X_j)v_m(y,z),\quad X_j=(j/m)^2 .
$$
Use $t_v=0,t,2t,0$ cyclically, small fixed nonzero $t$, and set all other links to identity. For $r=\max(|y|,|z|)$, $R=\lfloor m/2\rfloor$, put $v_m=\max(0,\log(R/(1+r))/\log R)$, supported strictly inside each transverse block. Then $v_m(0)=1$, $\sum_{2D}|dv_m|^2\le C/\log R$, and $\sum_j|X_{j+1}-X_j|^2\le C/m$. Therefore all raw mixed rows vanish, the maximum elementary curvature tends to zero, and $\sum F_q^2\le Ct^2/(n\log n)$.

For an internal connector going first along $x$, then $y,z$, its exact phase is $t_vX_j$. The same-offset straight coarse $y,z$ paths have identity transport, so the four polar coarse links have phases $h_m(-t),h_m(-t),h_m(2t),0$, where
$$
h_m(u)=\operatorname{Arg}\left(n^{-1}\sum_{j=-m}^m e^{iuX_j}\right).
$$
All these averages lie in a fixed regular polar chart. As $m\to\infty$, the argument tends to that of $\mathbb E e^{iu Z^2}$ with $Z$ uniform on $[-1,1]$. The third cumulant of $Z^2$ is $16/945>0$, so $h(2t)-2h(t)=-(16/945)t^3+O(t^5)$ is nonzero for small fixed $t$. Consequently the coarse squared curvature stays bounded below while $n\sum F_q^2\to0$. This is an obstruction to the direct deterministic-connector shortcut, not to the repeated fixed-pitch canonical map below.

## Repeated centered map: first-birth witness

Use the literal uniform same-offset centered polar link maps at a FIXED pitch $M$, with common internal connectors and full transported polar holonomy mean. Their required path and filling stencils have bounded size for fixed $M$. Define $X_D=(\sum_{p\in D}F_p^2+\sum_{e\in D}G_e^2)^{1/2}$ over a set of physical rows, including all actual preimage stencils $D^-$ needed at one step. If the fine maximum $S=\max(F,G)$ on those stencils is sufficiently small, then
$$
X_D'\le (\sqrt M+C_M S)X_{D^-}.
$$
The exact leading factor is important.

For the magnetic term, at each fixed offset the four common internal connectors cancel in the coarse plaquette word, leaving the actual straight $M\times M$ square. Its chord is bounded by the sum of its $M^2$ elementary chords. Different offset contours for one coarse side differ by an actual bounded-size plaquette filling, so their spread is $O_M(S)$. The product of averaged contours differs from the averaged product only at terms of degree at least two in these spreads, by expansion around one reference contour. Polar projection similarly differs from the average at quadratic order: its derivative at a group point is tangent projection, and each actual constituent projects to itself, cancelling the averaged linear term. These errors are bounded in local $\ell^2$ by $C_M S X_{D^-}$. The leading positive square-sum average has operator norm at most $\sqrt M$: Cauchy costs $M^2$, averaging offsets costs $M^{-3}$, and each fine plaquette occurs in exactly $M^2$ offset tilings of its orientation.

For the mixed term, at one offset let $U_s$ denote the actual root-to-root contour and $H_v(s),H_w(s)$ the holonomies transported to the same roots. Then $H_v(s)U_s-U_sH_w(s)$ is isometric to the mixed difference along the actual length-$M$ straight path, bounded by $k$ times its sum of $G$. Set $A=\operatorname{avg}U_s$, $B=\operatorname{avg}H_v(s)$, $C=\operatorname{avg}H_w(s)$. The difference of $BA-AC$ from the averaged exact intertwiner is a covariance of gauge spread $O_M(S)$ and holonomy spread $O_M(kS)$. The site polar corrections are quadratic in the latter spread, hence bounded after division by $k$. With $V=P(B)$ and $W=P(C)$, use
$$
VP(A)-P(A)W=[P(VAW^*)-P(A)]W .
$$
Near the reference group point $P$ has Lipschitz bound $1+C_M S$, so there is no curvature divided by $k$ error. Divide by $k'=k/M$: the leading mixed operator is $M$ times the averaged path sum; Cauchy costs $M$, each fine edge occurs in $M$ offset tilings, and the average costs $M^{-3}$, giving squared norm factor $M$. The error is again $C_M S X_{D^-}$.

For $n=M^j$, recursively enlarge the finite ancestry preimages of a target depth-$j$ row; their oldest diameter is $O_M(n)$. If raw $X_0\le \delta/(4\sqrt n)$ with fixed sufficiently small $\delta$, the one-step estimate and induction give
$$
X_i\le (\delta/2)M^{-(j-i)/2},\qquad 0\le i\le j.
$$
Indeed the accumulated multiplicative nonlinear correction is bounded by $\exp(C'_M\sum_i X_i)$, at most two by small $\delta$ and the geometric sum. Every prior polar chart is admitted and the final row is strictly below $\delta$. Contrapositively a depth-$j$ hard row requires raw positive energy at least
$$
\lambda_0 X_0^2\ge \lambda_0\delta^2/(16n).
$$
The conclusion does not require the rough endpoint to admit an ordinary chart. It is not the false direct-depth uniform energy comparison above.

For literal raw ancestor energy, choose fresh hard rows in increasing scale order, declaring a new row fresh only when its ancestor patch is disjoint from all earlier-scale fresh patches. Same-scale patches have uniformly bounded overlap $D_M$; assign to each a fraction $b/D_M$ of its literal constituent energy, $b<1$. Distinct-scale fresh patch unions are disjoint, so no energy ID is charged twice beyond its available fraction. Later intersecting rows are continuing rather than fresh, and each earlier token can meet only $O_M(1)$ such rows per later scale. This is a geometric count, not a proof of automatic expiry or availability of historically owned shares.

## Exact partial Haar coordinates

For the random-anchor map, each selected coarse link path crosses one private common face link. Solve for that actual crossing from the selected coarse transporter; the formula is left/right group multiplication, possibly inversion, and preserves Haar. Fixed-root rebasing adds only internal transports. Distinct faces have distinct crossings. In a hybrid selected map, unmarked canonical face contours use only their own face crossings and internal block links, so the affected selected crossing is absent from every unmarked constraint.

For a selected block, write transported holonomies as $\Omega_a R_s$ with anchor $R_a=I$. Product Haar becomes Haar in $\Omega_a$ and the relative $R_s$. Spread testing depends solely on $R_s$, and the mean is $\Omega_a M(R)$, including $M=I$ in the fallback. Replacing the anchor by the mean is another Haar translation. Unmarked site constraints use disjoint blocks; all gauge constraints are independent of site holonomies. Thus exact partial coarse Haar substitution leaves all unmarked original outputs functions of the remaining latent coordinates alone. The field-dependent selection weight, physical indicators, signed density and original affected outputs must remain INSIDE the fibre integral. Original affected means are generally dependent functions of the new coarse and latent coordinates. Holding both means as independent Haar variables is false even on flat internal links, where the two equal-weight means coincide.

The raw geometric witness is not a normalized defect probability. In the static regime $n\asymp x^\alpha$, the required energy $x\delta^2/n$ can be much smaller than the typical microscopic high-fluctuation action $O(n^3)$. Relaxing the whole ancestor patch action then costs exponential entropy in $n^3$. Coherent conditional excess energy and the actual normalized signed reference must still be estimated. See [Positive concentration](positive_concentration.md) for precise ordinary and Gaussian-reference results; the compact interacting complement remains open.
