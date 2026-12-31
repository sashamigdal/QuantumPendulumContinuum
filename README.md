# The two-arc continuum limit of a closed spherical walk

Lean proves the continuum limits of the [midpoint](Spherical/GeometricLimit.lean) and [vertex](Spherical/VertexLimit.lean) observables on the unit two-sphere for every real field. It identifies the limiting midpoint ratio with the [Brownian loop expectation](Spherical/BrownianLoop.lean) and proves the [two-step comparison in Eq. S38.22](Spherical/SharpPair.lean). It constructs the [closed path measure](Spherical/PathLimit.lean) at finite length and proves the [two-vorticity limit at separated marks](Spherical/Vorticity.lean). For even walks and fixed real $h\ne0$, it proves the [integrated correlation limit](Spherical/Correlation.lean) $N C_N(h)\to C(h)$ of Theorem S38.20, including the case of zero lower angular cutoff. These concrete theorems require no estimates or operator identifications as assumptions.

The source is Theorem 6.7(a–c) of [Alexander Migdal, *The Quantum Pendulum of Turbulent Flow*](https://arxiv.org/abs/2607.05745v9), with the finite trace identities and convergence results in [Supplement S38](https://arxiv.org/src/2607.05745v9/anc/supplement.pdf), Lemmas S38.2–3, Theorems S38.4–5, the corollary on endpoint phases, Propositions S38.18–19 and Theorem S38.20. The five original statements and six harmonic comparison statements are listed below.

Let the walk have $N$ steps and the marks be $m$ steps apart. Write $\delta=\pi-\beta$ and $y=1-x$. Take any sequence with $N\to\infty$ through even integers and

```math
\frac{m}{N}\to x\in(0,1),\qquad \sqrt{N}\,\delta\to\xi>0,\qquad h_N\to h\in\mathbb R .
```

In the spherical model, put $H_b=-\Delta_{S^2}/4+(b^2/16)\sin^2\Theta$ and $K(b,t)=e^{-tH_b}$. Define

$$
Z(h)=\mathrm{Tr}\left[
 K\left(\frac{h}{2x},\xi^2 x\right)
 K\left(-\frac{h}{2y},\xi^2 y\right)\right].
$$

Write $Z_N$ for the midpoint integral at field $h_N$ and $W_N$ for its zero-field mass. The [geometric limit theorem](Spherical/GeometricLimit.lean) proves all four assertions

$$
Z_N\to Z(h),\qquad W_N\to Z(0),\qquad
W_N\ne 0\ \text{eventually},\qquad
\frac{Z_N}{W_N}\to\frac{Z(h)}{Z(0)}.
$$

The free trace is evaluated in Lean. The constant harmonic contributes one, so the limit is nonzero.

$$
Z(0)=\sum_{\ell\ge0}(2\ell+1)e^{-\xi^2\ell(\ell+1)/4}\ge1.
$$

## Brownian loop representation

For Theorem 6.7(b), fix a unit vector $e$ and put $T=\xi^2$. Lean [constructs a continuous process](Spherical/LoopProcess.lean) $n_s$ on the sphere, starting uniformly and returning to its starting point at time $T$. With $\Theta_s=\arccos(e\cdot n_s)$, [brownian_loop_sin_sq](Spherical/BrownianLoop.lean) proves

```math
\frac{Z(h)}{Z(0)}=\mathbb E\!\left[\exp\!\left(
-\int_0^{xT}\frac{h^2}{64x^2}\sin^2\Theta_s\,ds
-\int_{xT}^{T}\frac{h^2}{64y^2}\sin^2\Theta_s\,ds
\right)\right].
```

The same probability space and process work for every $0<x<1$, real $h$ and direction $e$ at fixed $T>0$. `brownian_loop_formula_axis` includes integrability of the weight. `midpoint_brownian_limit` gives convergence from the finite ratio directly to this expectation.

The [free heat kernel](Spherical/LoopKernel.lean) acts on degree $\ell$ by $e^{-s\ell(\ell+1)/4}$. `Loop.generator_mode` computes its right derivative at zero on each harmonic, giving the generator $\Delta_{S^2}/4$. The [finite-dimensional distributions](Spherical/LoopMesh.lean) multiply successive kernels, including the last transition back to the initial point, and divide by the diagonal kernel $Z(0)$. Lean proves consistency under deletion of times and [constructs the probability law](Spherical/LoopLaw.lean). A [fourth moment estimate](Spherical/LoopMoment.lean) and [dyadic argument](Spherical/LoopContinuous.lean) give a continuous version.

For each finite partition, [joint_trace](Spherical/LoopObs.lean) identifies the weighted expectation with an ordered trace after multiplication by $Z(0)$. The [product formula](Spherical/Trotter.lean) gives Hilbert–Schmidt convergence on each arc and convergence of the paired trace. The [limit of the sampled weights](Spherical/LoopGridFK.lean) yields the two occupation integrals.

## Averaging over the scaled angle

For Theorem 6.7(c), put $u=N(\pi-\beta)^2$ and let $\mu$ be any fixed probability law on $u>0$. Write $R_N(u)$ for the finite midpoint ratio at $\beta=\pi-\sqrt{u/N}$ and $R(u)$ for its trace limit at $\xi=\sqrt u$. With the paper's interval $I_N=(0,N\pi^2/36]$, [midpoint_angle_average_paper](Spherical/PaperCutoff.lean) proves

```math
\frac{\int_{I_N} R_N(u)\,d\mu(u)}{\mu(I_N)}
\longrightarrow \int_{(0,\infty)} R(u)\,d\mu(u).
```

The upper endpoint is included even when it carries mass. The retained probability tends to one, so the normalization is valid for all sufficiently large $N$. The bound $|R_N(u)|\le 1$ gives dominated convergence. Either parity of the mark separation is allowed.

[ScaledAngles](Spherical/ScaledAngles.lean) also treats the full physical interval $0<u<N\pi^2$ for both midpoint and vertex ratios. The vertex result selects a fixed separation parity.

## Vertex observable and the two parities

Let $y=1-x$, $z=h/(4xy)$ and $D_a$ multiply by $`\exp(ia\,\hat e\cdot n)`$. Let $K_x$ and $K_y$ denote the two heat factors in $Z(h)$. Using the mean positions of the vertices instead of the midpoints leaves a phase at each mark. For fixed separation parity $\varepsilon=(-1)^m$, [vertex_integral_limit](Spherical/PathLimit.lean) proves

$$
Z_N^{\mathrm v}\longrightarrow \mathrm{Tr}\left[D_z K_x D_{-\varepsilon z} K_y\right].
$$

The normalized expectation converges to this trace divided by $Z(0)$. The phase at the second mark is $D_{-z}$ for even $m$ and $D_z$ for odd $m$. [vertex_mark_correction](Spherical/VertexPath.lean) derives the endpoint correction on the polygon. [vertexObservable_trace](Spherical/VertexMeasure.lean) proves the exact finite formula for any unit axis.

[geometric_uniform](Spherical/GeometricLimit.lean) and [vertex_uniform](Spherical/VertexUniform.lean) give compact-uniform convergence of each numerator, mass and ratio for parameters $(m/N,\sqrt{N}\delta,h_N)$ in the interior domain. The vertex theorem selects the branch from the actual parity on each walk. It allows alternating parities without equating their limiting values.

## From a geometric walk to a trace

Start $X_0$ uniformly on $S^2$. At each step choose $X_{k+1}$ uniformly on $X_k\cdot X_{k+1}=\cos\beta$ using a fresh circle angle. For $s>0$ the endpoint kernel is

$$
p_s(c)=\sum_{\ell=0}^\infty(2\ell+1)e^{-s\ell(\ell+1)}P_\ell(c).
$$

For $0<\beta<\pi$, every integer $N\ge6$ and arbitrary bounded complex Borel functions $F_0,\ldots,F_{N-1}$, [closed_walk_identification](Spherical/Identification.lean) proves

$$
\lim_{s\downarrow0}\mathbb E\left[
  \left(\prod_{k=0}^{N-1} F_k(X_k)\right)p_s(X_0\cdot X_N)
\right]
=\mathrm{Tr}\left[M_{F_0}T_\beta\cdots M_{F_{N-1}}T_\beta\right].
$$

Here $T_\beta$ is circle averaging and $M_F$ is multiplication by $F$. The trace converges absolutely in every countably indexed Hilbert basis. The proof factors the product into two Hilbert–Schmidt operators. It includes odd lengths for this identity. At even lengths the [mass](Spherical/WalkMass.lean) is at least one and the normalized midpoint integral has modulus at most one.

## Continuous functions of the whole path

At fixed $N\ge6$ and $0<\beta<\pi$, [closed_path_extension](Spherical/PathLimit.lean) proves that a unique finite positive Borel measure $\mu_{N,\beta}$ on $(S^2)^N$ satisfies, for every continuous complex function $F$ of all the vertices,

```math
\lim_{s\downarrow0}\mathbb E\left[F(X_0,\ldots,X_{N-1})\,p_s(X_0\cdot X_N)\right]
=\int F\,d\mu_{N,\beta}.
```

The proof uses [uniform density of finite sums of products](Spherical/JointDensity.lean), [domination by the regularized mass](Spherical/PathFunctional.lean) and [Riesz–Markov representation](Spherical/PathMeasureRiesz.lean). The total mass is the free trace. The law is invariant under [simultaneous rotations](Spherical/PathMeasure.lean) and [cyclic relabeling](Spherical/PathCyclic.lean). [Every edge](Spherical/PathMeasureEdges.lean), including the last-to-first edge, has the prescribed angle almost surely. [Bounded Borel products](Spherical/PathBorel.lean) integrate to the original closed trace.

For even $N$, [normalizing by the mass](Spherical/PathProbability.lean) gives a probability measure with uniform one-vertex marginals. The extension above takes the heat return time to zero at fixed length. The subsequent large-$N$ theorems concern the two specified observables.

## Proof of the finite formula

| Step | Lean result |
| --- | --- |
| Sphere and angles | [Geo](Spherical/Geo.lean) defines the sphere in real Euclidean three-space and the uniform law from Haar measure. [GeoAverage](Spherical/GeoAverage.lean) proves independence of the tangent frame. [CircleLaw](Spherical/CircleLaw.lean) proves the full circle is the support of the step law. |
| Complete basis | For a point $(z,u,v)$ with $w=u+iv$, the coefficients of $(w+2zt-\bar w t^2)^\ell$ give [explicit harmonics](Spherical/HarmonicPoly.lean). The [height recurrence](Spherical/HarmonicPolyMatrix.lean) and [Stone–Weierstrass argument](Spherical/Density.lean) prove density. [Orthogonal](Spherical/Orthogonal.lean) constructs the unitary transform on all of $L^2$. |
| Geometric operators | [spherical_averaging](Spherical/SphereTrace.lean) identifies the circle integral almost everywhere with the Legendre diagonal. [spherical_multiplication](Spherical/Identification.lean) identifies the Jacobi and exponential matrices with multiplication by $z$ and $e^{ibz/2}$. |
| Endpoint closure | The [addition theorem](Spherical/Addition.lean) yields the [heat-kernel series](Spherical/HeatKernel.lean). Lean verifies [positivity, unit integral and uniform approximation](Spherical/HeatPositive.lean), then [passes to the trace limit](Spherical/ClosedWalk.lean) by summable domination. |
| Midpoint observable | [Path](Spherical/Path.lean) integrates the physical midpoint weight along the open walk. [axis_path_trace](Spherical/Identification.lean) proves the exact two-arc trace for every unit measuring direction and either parity of the separation. |

The distinction between the two endpoints matters. With radius $r=1/(2\sin(\beta/2))$, use $r(X_k+X_{k+1})/2$ for each midpoint, wrapping the final index to $X_0$. The difference of the two arc means gives $Q_m$. The [phase identity](Spherical/Hairpin.lean) derives the vertex weights for $e^{ihN\hat e\cdot Q_m}$. The heat kernel still uses the **open** endpoint $X_N$. Closure is taken at fixed $N$ before the continuum limit.

## Proof in harmonic coordinates

Import [Spherical](Spherical.lean) and open `Pendulum.Spherical`. The space is complex $\ell^2$ with index $i=\ell^2+\ell+m$ for the harmonic of degree $\ell$ and magnetic index $m$. The [azimuthal convention](Spherical/SphereL2.lean) gives the factor $e^{-im\varphi}$ under rotation of the argument by $\varphi$. In the formulas for walk lengths, $m$ instead denotes the separation of the marks.

The [full angular step](Spherical/Oblique.lean) covers $0<\beta<\pi$. The [small-angle step](Spherical/Step.lean) used in the limit is diagonal with entries $p_\ell=P_\ell(\cos\delta)$ for $0<\delta\le\pi/4$. This range holds eventually in the stated limit. The [cosine matrix](Spherical/Latitude.lean) $Z$ connects adjacent degrees at fixed magnetic index. Its coefficient from $\ell$ to $\ell+1$ is

$$
\sqrt{\frac{(\ell+1)^2-m^2}{(2\ell+1)(2\ell+3)}}.
$$

The reverse coefficient is given by the adjoint. Lean proves that $Z$ is a self-adjoint contraction and that the [half phases](Spherical/Phase.lean) $U_b=\exp(ibZ/2)$ are unitary. Below, $Z$ without an argument denotes this matrix and $Z(h)$ denotes the trace.

| Lean declaration | What is proved |
| --- | --- |
| [p_envelope](Spherical/Bound.lean) | The Legendre recurrence gives $p_\ell^4(1+g\delta^2\ell^2)\le1$ with $g=1/262144$. The proof includes both a uniform gap and high-degree decay. |
| [pair_smoothing](Spherical/Pair.lean) | A power of at least four gauged pairs is Hilbert–Schmidt. Its norm stays bounded on every positive limiting time scale, even for intervening contractions that mix degrees. |
| [quotient_limit](Spherical/Block.lean) | $(P_{b_n,\delta_n}-T_{\delta_n}^2)/(2\delta_n^2)$ is eventually bounded in operator norm and tends strongly to $V_b=-b^2(I-Z^2)/16$. |
| [rotor_generator](Spherical/Rotor.lean) | The contraction semigroup has right derivative $-\ell(\ell+1)/4+V_b$ on each harmonic. Its Duhamel equation, uniqueness, strong continuity and positive-time Hilbert–Schmidt bound are proved. |
| [arc_tail](Spherical/Rotor.lean) | The high-degree tail is eventually bounded by $C/L$ for every fixed $L\ge2$, with the same $C$ for all cutoffs. |
| [block_limit](Spherical/Block.lean) | The single-arc product tends to the rotor in Hilbert–Schmidt norm whenever $2r\delta^2\to t>0$, $\delta\to0$ through positive angles and $b_n\to b$. |
| [continuum_uniform](Spherical/Uniform.lean) | One threshold for even $N$ controls the errors in the numerator, denominator and ratio, and excludes zero denominators, on each compact subset of $(0,1)\times(0,\infty)\times\mathbb R$. |

**How the estimates enter.** The proof of §§S38.6–11 follows a different route in several places. The [Jacobi energy argument](Spherical/High.lean) gives sufficient constants without invoking the sharp Bernstein inequality. The [smoothing proof](Spherical/Layers.lean) decomposes a decreasing diagonal bound into projections of rank $L^2$. The [commutator estimates](Spherical/Commutator.lean) and [second variation](Spherical/VariationLimit.lean) identify the potential. A [discrete Dyson expansion](Spherical/DysonStrong.lean) with a factorial remainder proves strong convergence. This avoids the fourth-derivative estimate on sampled heat orbits. The [trace calculus](Spherical/Calculus.lean) then promotes strong convergence to Hilbert–Schmidt and trace convergence. There is no finite-dimensional truncation in the statement.

## The two-step estimate in Eq. S38.22

For $0<\delta\le\pi/4$, $b\in\mathbb R$ and every $\psi\in L^2(S^2)$, put $c_b=|b|+b^2/2$. [pair_domination and pair_norm_sharp](Spherical/SharpPair.lean) prove

```math
\left|(\widetilde P_{b,\delta}-T_\delta^2)\psi\right|
\le c_b\,\delta^2 T_\delta^2|\psi|\quad\text{almost everywhere},
\qquad
\left\|\widetilde P_{b,\delta}-T_\delta^2\right\|
\le c_b\,\delta^2.
```

The [mirror symmetry of the two steps](Spherical/MirrorAngles.lean) gives the [pointwise estimate on continuous functions](Spherical/SharpPairContinuous.lean). Density and closedness of the order on real $L^2$ extend it to every input. The modulus is taken on the sphere before the two averages. `pair_domination_rep` spells out those averages for any representative. [SphereTransfers](SphereTransfers.lean) gives both inequalities for the harmonic operators as well.

## Two vorticities at separated marks

[Proposition S38.19 in Lean](Spherical/Vorticity.lean) starts with the two actual marked edges of a closed polygon. The [finite weight](Spherical/Contact.lean) is Eq. (S8.7) in rescaled units with the common factor $\nu^2$ omitted. It uses the centered midpoint crossed with the jump, the two oriented contacts, and the half-site correction in **each** contact. The field uses the vertex arc sums.

Let $\kappa=1/2-x$ and $\varepsilon=(-1)^m$. Write $\oint$ for integration against the unnormalized closed path measure. Under the scaling at the start of this page and with fixed separation parity, `vorticity_limit` proves

$$
N\oint \Phi_{0m}\exp(ih_N N\hat e\cdot Q_m^{\mathrm v})
\longrightarrow
\frac{\kappa}{8}
\left[\frac{\xi^2}{2}(T_1-\varepsilon T_2)-2i(U_1-\varepsilon U_2)\right].
$$

For the probability measure the limit is divided by $Z(0)$. [vorticity_uniform](Spherical/VorticityUniform.lean) proves both limits uniformly on compact subsets of the interior domain, using the actual parity on each walk. The axis can vary with $N$.

The [four contractions](Spherical/Numerator.lean) in `vorticityNumerator_eq` give the normalization and signs of Eq. (S36.3). The outgoing current is expressed by its gauged commutator on harmonics. The trace for the second edge starts at that edge, exchanging the two arcs.

| Step | Lean result |
| --- | --- |
| Expand the two contacts | [pairWeight_exact](Spherical/Contact.lean) retains the complete finite correction. [polygonMean_sq_bound](Spherical/MeanSquare.lean) controls the mean square by $C/N^2$ on compact positive intervals of $N\delta^2$. |
| Control an outgoing step | [difference_bound](Spherical/Difference.lean) uses conditional variance. [markedPair_trace_limit](Spherical/DifferenceMarked.lean) identifies the insertion $U_b[\Delta/4,M_a]U_b^{-1}K$ by testing its adjoint on a dense family. |
| Cancel the product of curls | [wedge_trace_bound](Spherical/WedgeEstimate.lean) gives an $O(\delta^4)$ trace for two antisymmetric insertions. [curlProduct_limit](Spherical/CurlLimit.lean) and [separated_reduction](Spherical/PairReduction.lean) remove the terms that vanish after multiplication by $N$. |
| Treat both increments | [increment_limit](Spherical/IncrementLimit.lean) moves the starting point of the closed polygon to the second mark and sums the three Cartesian components. |
| Differentiate a common source | [tilt_source_trace](Spherical/TiltSource.lean) and [tiltTrace_limit](Spherical/VectorField.lean) shift both fields by the same vector. [vector_mean_limit](Spherical/VectorMean.lean) proves derivative convergence for every direction with arbitrary continuous factors at both marks. [tiltHeatTrace_deriv](Spherical/TiltTraceResponse.lean) gives the two Duhamel terms. |

## Integrated correlation of even walks (Theorem S38.20)

[conditional_correlation_limit](Spherical/Correlation.lean) proves, for fixed real $h\ne0$ and any unit axis, that the finite denominator is eventually nonzero and

$$
N C_N(h)\longrightarrow C(h)=\frac{\widehat G(h)}{\widehat Z(h)}
\qquad (N\to\infty,\ N\ \mathrm{even}).
$$

Take $0\le\beta_{\ast}<\pi$ and a measurable integrable angle density on $(\beta_{\ast},\pi)$ with $\rho(\pi-\delta)\sim a\delta^q$, $a>0$ and $q>-1$. When $\beta_{\ast}=0$, assume also $\rho(\beta)=O(\beta^p)$ at zero for some $p>-1$ with $q<5+4p$. A density bounded near zero therefore covers $q=0,1,2,4$. For the [bulk alone](Spherical/IntegratedEven.lean), $q<9+4p$ suffices. The Lean statements allow real weights satisfying these conditions without imposing normalization or positivity away from the endpoint.

**Finite sums.** At each angle, divide by the finite return mass $W_N$ to form the closed walk probability. Sum over $i<j$, using the vertex phase for the two vorticities and the midpoint phase for the bulk. The rescaled numerator includes the subtraction of $1/(2N)$ times the sum of the coincident terms. The [exchange of the two marks](Spherical/PairSwap.lean), [bulk symmetry](Spherical/BulkSwap.lean) and [cyclic averaging](Spherical/Unordered.lean) give the factors $N/2$ and $N^2/2$ multiplying $G_N$ and $D_N^{\ast}$ respectively. Thus

```math
\begin{aligned}
G_N &= \sum_{m=1}^{N-1}\left\langle\Phi_{0m} e^{ihN\hat e\cdot Q_m^{\mathrm v}}\right\rangle_\beta
 -\frac1N\left\langle B_0^2 e^{ihN\hat e\cdot(m_0-A)}\right\rangle_\beta,\\
D_N^{\ast} &= \frac1N\sum_{m=1}^{N-1}\frac{Z_N(m,\beta;h)}{W_N}.
\end{aligned}
```

Here $m_0$ is the first edge midpoint and $A$ is the mean momentum. [rescaled_correlation](Spherical/Correlation.lean) identifies $N C_N$ with the ratio of the two angular integrals. The averaging over angles precedes division.

**Limit.** [integrated_even_walk](Spherical/IntegratedEven.lean) proves integrability for all sufficiently large even $N$ and the joint limit

```math
\frac{N^{(q+1)/2}}{a}\int_{\beta_{\ast}}^\pi \rho(\beta)\,(G_N,D_N^{\ast})\,d\beta
\longrightarrow (\widehat G,\widehat Z).
```

With $w(\xi)=\xi^q/Z(0)$ and $\mathrm{num}_\varepsilon$ the bracket in the separated limit above, the two values are

```math
\begin{aligned}
\widehat G &=\frac18\int_0^1 \left(\frac12-x\right)dx
 \int_0^\infty w(\xi)\frac{\mathrm{num}_{+} + \mathrm{num}_{-}}{2}\,d\xi,\\
\widehat Z &=\int_0^1 dx\int_0^\infty w(\xi)\,\mathrm{Tr}[K_x K_y]\,d\xi>0.
\end{aligned}
```

**Short arcs and large scaled angles.** For $\beta$ bounded away from zero, [vorticity_decay](Spherical/AllContact.lean) gives the following bound at $x=m/N$.

$$
N\left|\left\langle \Phi_{0m} e^{ihN\hat e\cdot Q_m^{\mathrm v}}\right\rangle_\beta\right|
\le C e^{-cN(\pi-\beta)^2}\left(1+\frac{1}{\sqrt{\min(x,1-x)}}\right).
$$

The [two parity sums](Spherical/AllMarks.lean) give equal weights even with this endpoint singularity. [Absolute integrability](Spherical/ContactDensity.lean) justifies the order of integration in the paper. [limitingBulk_pos](Spherical/BulkPositive.lean) proves strict positivity of the limiting denominator.

**Small turning angles.** [fast_block_decay](Spherical/FastBlock.lean) uses rotations over blocks of order $1/\sqrt\beta$ to obtain exponential decay in $N\sqrt\beta$ on the long arc. At smaller angles a [periodic cutoff near the poles](Spherical/MaskedBlock.lean) and the [area of the excluded caps](Spherical/CapArea.lean) give [bounds on both observables](Spherical/TinyAngles.lean) for $N^{-R}\le\beta\le N^{-2+2\epsilon}$. They are $O(N^{-1+4\epsilon})$ for $G_N$ and $O(N^{-3+4\epsilon})$ for $D_N^{\ast}$. Below $N^{-R}$ the proof uses an [absolute bound](Spherical/ContactGrowth.lean) of order $N^2$ and chooses $R$ with $R(p+1)>(q+1)/2+2$. [Integrating the three ranges](Spherical/ZeroEndpoint.lean) gives the result down to zero.

**Related results.** [pair_insertion_limit](Spherical/WeakInsertion.lean) covers Corollary S38.6 with one weakly converging and one strongly converging insertion, both bounded. [feynman_kac](Spherical/TraceBounds.lean) proves reality and the two trace inequalities in Eq. (S38.18),

$$
Z(0)\exp\left(-\frac{h^2\xi^2}{64x(1-x)}\right)\le Z(h)\le Z(0).
$$

## The original five comparison statements

The independent [Challenge](Challenge.lean) and the [Solution](Solution.lean) use the namespace `PendulumContinuum`. The source numbers below refer to revision 87. The first five targets retain their original statements. The operator estimates are hypotheses in the abstract argument and conclusions in the concrete spherical models.

| Declaration | Result | Source |
| --- | --- | --- |
| `continuum_limit` | Both trace limits, eventual nonvanishing and the normalized limit for either parity of the separation. | Sequential part of Theorem 6.7(a) and Theorem S38.4, pp. 207–208 |
| `block_limit` | Convergence of a single long product in the supplied size, interpreted as the Hilbert–Schmidt norm. | Theorem S38.5, Eq. (S38.15) |
| `arc_tail` | For each fixed cutoff $L\ge2$, an eventual bound of order $1/L$ with an explicit constant. | §S38.11, pp. 213–214, shorter proof |
| `arc_scaling` | The step tends to zero, the pair count diverges and the heat time tends to $\xi^2x$. | Eq. (S38.13) and the pair counts in Lemma S38.3 |
| `field_limit` | The finite field on an arc tends to $h/(2x)$ for a positive limiting fraction $x$. | Eqs. (S38.8) and (S38.14) |

The last two results are scalar limits independent of the operator hypotheses. The single-block results allow any step sequence tending to zero under the stated estimates. For the walk the positive limiting scaled angle ensures that $\delta$ is eventually positive.

## Six additional harmonic comparison statements

[Harmonic](Harmonic.lean) defines the operators on square-summable coefficients. [Sphere](Sphere.lean) builds the heat family from bounded Laplacian cutoffs and controls the one-pair error along that heat orbit. This proof shares the Legendre and smoothing results with the Dyson proof. The following six targets are in `PendulumContinuum`.

| Declaration | Result |
| --- | --- |
| `harmonic_model` | The coefficient operators have their prescribed actions, and the bounded heat approximations converge strongly. |
| `sphere_pair_bound` | For $\lvert b\rvert\le B$ the operator error is at most $(4B+11B^2+14B^3+13B^4)\delta^2$. This weaker bound suffices for convergence. |
| `sphere_estimates` | The harmonic operators satisfy the abstract trace calculus and the analytic estimates. |
| `sphere_block_limit` | Each long product converges in Hilbert–Schmidt norm. |
| `sphere_limit` | The two traces and the ratio converge under the scaling conditions alone. |
| `free_pairing` | The free trace equals the harmonic sum with multiplicities $2\ell+1$. |

[Agreement of the operators](Sphere/Agree.lean) identifies the cutoff heat limit with the Dyson rotor at every nonnegative time. [OnSphere](Sphere/OnSphere.lean) identifies the finite trace with the walk. [SphereTransfers](SphereTransfers.lean) applies the harmonic estimates to the Dyson rotor and the geometric proofs of Theorem 6.7(b) and Eq. S38.22 to the harmonic model. These transfers and the two new results are checked separately from the eleven comparison targets.

## The finite midpoint and free traces

Let $T$ be one free step in the slow directions. The fields are
$\lambda_1=h_N N/(2m\cos(\delta/2))$ and
$\lambda_2=-h_N N/(2(N-m)\cos(\delta/2))$.
For $j=1,2$ write $U_j$ for multiplication by $`\exp(i\lambda_j\,\hat e\cdot\omega/2)`$ on the sphere as proved in [spherical_multiplication](Spherical/Identification.lean). Put

$$
P_i=(U_i T U_i^{-1})(U_i^{-1} T U_i),\qquad
r_1=\left\lfloor m/2\right\rfloor,\qquad
r_2=\left\lfloor (N-m)/2\right\rfloor.
$$

The letter $n$ in the Lean files indexes the sequence of walks. All finite operators may vary along that sequence. The two traces are split into pairs of factors, with `form A B` interpreted as $\mathrm{Tr}(AB)$.

| Quantity | First factor | Second factor |
| --- | --- | --- |
| `midpointTrace` ($Z_N$) | $P_1^{r_1}$ | $X P_2^{r_2}$ |
| `freeTrace` ($W_N$) | $T^{2r_1}$ | $T^{N-2r_1}$ |

For even $m$, $X=I$. For odd $m$ each arc leaves one step. In (S38.12) the exponent on the second arc is written $r_2-1$ using that equation's convention $N-m=2r_2-1$. The floor above gives exactly this exponent. The join is

$$
X=(U_1 T U_1^{-1})(U_2^{-1} T U_2).
$$

For the spherical specialization, take the left gauge to be $(U_1,U_1^{-1})$ and the right gauge to be $(U_2^{-1},U_2)$. Thus the second pair reverses the order of the factors in its spare step. The proof uses a common $T$ throughout. It derives strong convergence of the join to the identity and checks the free exponent split for even $N$. The separation parity may change along the sequence.

## Hypotheses of the abstract comparison statements

Convergence on each fixed harmonic alone cannot justify taking the trace. For example, projections onto successive vectors of an orthonormal basis tend strongly to zero, yet each has trace one. For closed random walks, the high-degree estimate below controls the tail of the product. It lets us pass from convergence on individual harmonics to convergence of the two-arc trace.

[Pendulum.lean](Pendulum.lean) ports the operator proof described in §17.5 and §S38.17. [Continuum.lean](Continuum.lean) derives the two heat times and fields from the walk scaling, samples the reference orbit in §S38.11 and assembles the finite products with their prescribed exponents.

**Trace and phase data.** The ambient space is a nontrivial complex normed space. `Calculus` specifies a class of operators, a nonnegative size, test vectors, cutoffs and a complex pairing. Its hypotheses include the ideal bounds, a finite-column splitting inequality, vanishing tails for each fixed member of the class, subtraction in each argument and a Cauchy–Schwarz bound. On $L^2(S^2)$ these are the Hilbert–Schmidt class and norm, the spherical harmonics, the projection $Q_L$ onto degrees $\ell\ge L$ and the trace pairing. There are $L^2$ retained columns.

For every admissible sequence, both free factors eventually belong to the Hilbert–Schmidt class. Their product is $T^N$, so the spherical pairing then gives $\mathrm{Tr}(T^N)$ independently of the split. In the abstract theorem the pairing is a total function, with no cyclicity axiom. Its values outside the class do not affect the limit.

`Mark` requires eventual contractivity and strong convergence to the identity. For the two spare steps, `Gauge` assumes eventually contractive outer and inner factors $U,V$, eventual $UV=I$, and convergence of $V_n f$ for every fixed $f$. The concrete proof constructs these factors from the exponential of the cosine matrix.

**One long product.** Let $\delta\to0$, $\tau=\delta^2$, $P$ be a pair, $R$ the free pair, $b_n\to b$ and $2r\tau\to t>0$. The hypotheses in `Estimates` are imposed separately on the two field arcs and the two free arcs.

- Eventually $P,R$ are contractions and $\lVert P-R\rVert\le c\tau$ by (S38.22).
- For each fixed $L\ge2$, eventually $\lVert R^k Q_L\rVert\le u^k$ for all $k$, with $0\le u\le 1-gL^2\tau$ and $g>0$ independent of $L$. The paper uses $g=3/20$ from Lemma S38.10(d).
- The limiting operator belongs to the stated class. Eventually every $P^j$ with $2j\ge r$ belongs to it with size at most $M$ by Lemmas S38.11(b) and S38.12.
- For each test vector $Y$, the reference orbit $K(b,s)Y$ starts at $Y$ and is continuous at $s=t$. For the samples $v_j=K(b,2j\tau)Y$, the shorter proof in §S38.11 supplies the following defect bound for all sufficiently large $n$ and all $0\le j<r$.

$$
\lVert P v_j-v_{j+1}\rVert\le C_Y\tau(\tau+|b_n-b|).
$$

Lean proves that the accumulated error tends to zero because $r\tau\to t/2$ and $\tau+|b_n-b|\to0$. Separately, continuity at $t$ and $2r\tau\to t$ give $v_r\to K(b,t)Y$. The comparison uses a fixed family $K$ throughout the sequence. Only nonnegative times are sampled.

For the tail, the proof separates the last $\lfloor r/L\rfloor$ pairs, compares them with the free pairs and uses the size bound on the remaining product. Since $t/4\le r\tau\le t$ eventually, the resulting bound is

$$
\lVert P^rQ_L\rVert_2\le \frac{M}{L}\left(ct+\frac{2}{g(t/4)}\right).
$$

First fix $L$ and let the walk length grow, then increase $L$. The finite columns and the two tails give convergence in size, which controls the trace of the two arcs.

## Reproduction and provenance

The project uses Lean and Mathlib 4.37.1. With Git and elan installed, run the following from the repository root.

```sh
lake exe cache get
lake build Spherical Challenge Solution SphereTransfers
lake env lean Examples/Audit.lean
lake env lean Examples/HarmonicAudit.lean
lake env lean Examples/Midpoint.lean
lake env lean Examples/Vertex.lean
lake env lean Examples/Correlation.lean
```

[Examples/Midpoint.lean](Examples/Midpoint.lean) takes $N=2(n+1)$, $m=n+1$, $\delta=1/\sqrt N$ and any real field $h$. Both separation parities occur. It verifies both the geometric and harmonic limits. The limiting fields are $h$ and $-h$, so the numerator reduces to the trace of the time-one rotor.

[Examples/Vertex.lean](Examples/Vertex.lean) takes $N=4(n+2)$ and chooses $m=N/2$ or $m=N/2+1$. The two sequences have the same limiting fraction and opposite signs at the second mark.

[Examples/Correlation.lean](Examples/Correlation.lean) takes $N=2(n+3)$ and $\rho(\beta)=(q+1)(\pi-\beta)^q/\pi^{q+1}$. It proves that this is a probability density and checks the full correlation limit for every integer $0\le q<5$.

[Examples/Audit.lean](Examples/Audit.lean) checks the axiom dependencies of 494 declarations in the spherical development. [Examples/HarmonicAudit.lean](Examples/HarmonicAudit.lean) checks another 42, including the eleven comparison results, agreement and transfers. For a shorter check, run

```sh
lake env lean --stdin <<'EOF'
import Spherical
import SphereTransfers
#print axioms Pendulum.Spherical.Loop.process_spec
#print axioms Pendulum.Spherical.Loop.generator_mode
#print axioms Pendulum.Spherical.brownian_loop_sin_sq
#print axioms Pendulum.Spherical.midpoint_brownian_limit
#print axioms Pendulum.Spherical.midpoint_angle_average_paper
#print axioms Pendulum.Spherical.pair_domination
#print axioms Pendulum.Spherical.pair_norm_sharp
#print axioms Pendulum.Harmonic.Transfer.brownian_loop_formula
#print axioms Pendulum.Harmonic.Transfer.pair_domination
#print axioms Pendulum.Harmonic.Transfer.pair_norm_sharp
#print axioms Pendulum.Spherical.spherical_averaging
#print axioms Pendulum.Spherical.spherical_multiplication
#print axioms Pendulum.Spherical.closed_walk_identification
#print axioms Pendulum.Spherical.axis_path_trace
#print axioms Pendulum.Spherical.closed_path_extension
#print axioms Pendulum.Spherical.closedPathMeasure_unit_edges
#print axioms Pendulum.Spherical.vertex_integral_limit
#print axioms Pendulum.Spherical.vertex_uniform
#print axioms Pendulum.Spherical.vorticity_limit
#print axioms Pendulum.Spherical.vorticity_uniform
#print axioms Pendulum.Spherical.vorticityNumerator_eq
#print axioms Pendulum.Spherical.vorticity_decay
#print axioms Pendulum.Spherical.fast_block_decay
#print axioms Pendulum.Spherical.masked_block_decay
#print axioms Pendulum.Spherical.integrated_bulk_zero
#print axioms Pendulum.Spherical.integrated_even_walk
#print axioms Pendulum.Spherical.conditional_correlation_limit
#print axioms Pendulum.Spherical.physical_bulk_limit
#print axioms Pendulum.Spherical.physical_bulk_power_no_cutoff
#print axioms Pendulum.Spherical.limitingBulk_pos
#print axioms Pendulum.Spherical.geometric_limit
#print axioms Pendulum.Spherical.geometric_uniform
#print axioms Pendulum.Spherical.continuum_limit
#print axioms Pendulum.Spherical.continuum_uniform
#print axioms Pendulum.Spherical.block_limit
#print axioms Pendulum.Spherical.rotor_generator
EOF
```

The two audit files together name 536 theorems. To replay the same set and its dependencies with the six bundled checkers on Linux, run the following after the build. The export includes the kernel primitives used by Lake.

```sh
{
  sed -n 's/^#print axioms //p' Examples/Audit.lean Examples/HarmonicAudit.lean
  printf '%s\n' Quot Quot.mk Quot.lift Quot.ind propext Quot.sound Classical.choice \
    Nat.add Nat.sub Nat.mul Nat.pow Nat.gcd Nat.div Nat.mod Nat.beq Nat.ble \
    Nat.land Nat.lor Nat.xor Nat.shiftLeft Nat.shiftRight String.ofList Char.ofNat \
    List eagerReduce Nat String String.mk Char optParam autoParam semiOutParam outParam
} | LC_ALL=C sort -u > .lake/audit-names.txt
xargs lake env leanexport Spherical SphereTransfers Solution -- \
  < .lake/audit-names.txt > .lake/audit.ndjson
lake check --from-export=.lake/audit.ndjson --paranoid
```

The eleven targets build with `lake build Challenge Solution`. [Examples/Scalar.lean](Examples/Scalar.lean) instantiates the hypotheses on the complex line with identity operators and a genuine scalar trace. It takes $N=2(n+1)$, $m=n+1$ and $\delta=1/\sqrt N$, so the separation alternates between even and odd. This checks that the assumptions can hold together. The example is independent of the proof of the general theorem.

The eleven `sorry` bodies in the independent Challenge are intentional comparison targets. The solution and its dependencies contain no proof holes. [comparator.json](comparator.json) allows only `propext`, `Classical.choice` and `Quot.sound`. On Linux with bubblewrap available, run the comparison in a fresh checkout.

```sh
lake comparator --config=comparator.json --paranoid
```

Alexander Migdal supplied the physical formulation and directed the work. The original Lean 4.19.0 development is in `lean/Pendulum.lean` in [revision 87 on Zenodo](https://zenodo.org/records/25692833). OpenAI Codex assisted with the original formalization and prepared the port, the scaling and comparison proofs, the spherical-harmonic and geometric proofs and the examples. Claude Fable 5.2 contributed the harmonic cutoff proof, its six comparison statements and its agreement proofs. Codex integrated these with the Dyson proof, extended the two-step estimate to all of $L^2$ and constructed the continuous Brownian loop and its Feynman–Kac formula. [formalization.yaml](formalization.yaml) records the scope and local checks. Distributed under the [Apache License 2.0](LICENSE).
