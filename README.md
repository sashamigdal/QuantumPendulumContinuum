# The two-arc continuum limit of a closed spherical walk

As an even walk grows, what happens to the mean midpoint phase between two marks? Under the operator estimates below, Lean proves the sequential trace limit in Theorem 6.7(a), Eq. (6.18), of [Alexander Migdal, *The Quantum Pendulum of Turbulent Flow*](https://arxiv.org/abs/2607.05745v9). The correspondence between the walk and these operators is the analytic part of [Supplement S38](https://arxiv.org/src/2607.05745v9/anc/supplement.pdf).

Let the walk have $N$ steps and the marks be $m$ steps apart. Write $\delta=\pi-\beta$ and $y=1-x$. Take any sequence with $N\to\infty$ through even integers and

$$
\frac{m}{N}\to x\in(0,1),\qquad \sqrt{N}\,\delta\to\xi>0,\qquad h_N\to h\in\mathbb R .
$$

In the spherical model, put $H_b=-\Delta_{S^2}/4+(b^2/16)\sin^2\Theta$ and $K(b,t)=e^{-tH_b}$. Define

$$
Z(h)=\mathrm{Tr}\left[
 K\left(\frac{h}{2x},\xi^2 x\right)
 K\left(-\frac{h}{2y},\xi^2 y\right)\right].
$$

For the finite products defined below, `continuum_limit` proves all four assertions

$$
Z_N\to Z(h),\qquad W_N\to Z(0),\qquad
W_N\ne 0\ \text{eventually},\qquad
\frac{Z_N}{W_N}\to\frac{Z(h)}{Z(0)}.
$$

The hypothesis on the denominator is $Z(0)\ne0$. On the sphere the heat semigroup and the free harmonics give $Z(0)=\sum_{\ell\ge0}(2\ell+1)e^{-\xi^2\ell(\ell+1)/4}\ge1$. This evaluation is supplied by the paper. Lean proves convergence of the free product by applying the same operator argument at zero field.

## Five statements

The independent [Challenge](Challenge.lean) and the [Solution](Solution.lean) use the namespace `PendulumContinuum`. The source numbers below refer to revision 87.

| Declaration | Result | Source |
| --- | --- | --- |
| `continuum_limit` | Both trace limits, eventual nonvanishing and the normalized limit for either parity of the separation. | Sequential part of Theorem 6.7(a) and Theorem S38.4, pp. 207–208 |
| `block_limit` | Convergence of a single long product in the supplied size, interpreted as the Hilbert–Schmidt norm. | Theorem S38.5, Eq. (S38.15) |
| `arc_tail` | For each fixed cutoff $L\ge2$, an eventual bound of order $1/L$ with an explicit constant. | §S38.11, pp. 213–214, shorter proof |
| `arc_scaling` | The step tends to zero, the pair count diverges and the heat time tends to $\xi^2x$. | Eq. (S38.13) and the pair counts in Lemma S38.3 |
| `field_limit` | The finite field on an arc tends to $h/(2x)$ for a positive limiting fraction $x$. | Eqs. (S38.8) and (S38.14) |

The last two results are scalar limits independent of the operator hypotheses. The single-block results allow any step sequence tending to zero under the stated estimates. For the walk the positive limiting scaled angle ensures that $\delta$ is eventually positive.

## The two finite traces

Let $T$ be one free step in the slow directions. The fields are
$\lambda_1=h_N N/(2m\cos(\delta/2))$ and
$\lambda_2=-h_N N/(2(N-m)\cos(\delta/2))$.
For $j=1,2$ write $U_j$ for multiplication by $\exp(i\lambda_j\,\hat e\cdot\omega/2)$ on the sphere in the physical interpretation. Put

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

## What Lean uses and proves

Convergence on each fixed harmonic alone cannot justify taking the trace. For example, projections onto successive vectors of an orthonormal basis tend strongly to zero, yet each has trace one. For closed random walks, the high-degree estimate below controls the tail of the product. It lets us pass from convergence on individual harmonics to convergence of the two-arc trace.

[Pendulum.lean](Pendulum.lean) ports the operator proof described in §17.5 and §S38.17. [Continuum.lean](Continuum.lean) derives the two heat times and fields from the walk scaling, samples the reference orbit in §S38.11 and assembles the finite products with their prescribed exponents.

**Trace and phase data.** The ambient space is a nontrivial complex normed space. `Calculus` specifies a class of operators, a nonnegative size, test vectors, cutoffs and a complex pairing. Its hypotheses include the ideal bounds, a finite-column splitting inequality, vanishing tails for each fixed member of the class, subtraction in each argument and a Cauchy–Schwarz bound. On $L^2(S^2)$ these are the Hilbert–Schmidt class and norm, the spherical harmonics, the projection $Q_L$ onto degrees $\ell\ge L$ and the trace pairing. There are $L^2$ retained columns.

For every admissible sequence, both free factors eventually belong to the Hilbert–Schmidt class. Their product is $T^N$, so the spherical pairing then gives $\mathrm{Tr}(T^N)$ independently of the split. In the abstract theorem the pairing is a total function, with no cyclicity axiom. Its values outside the class do not affect the limit.

`Mark` requires eventual contractivity and strong convergence to the identity. For the two spare steps, `Gauge` assumes eventually contractive outer and inner factors $U,V$, eventual $UV=I$, and convergence of $V_n f$ for every fixed $f$. The identification of these factors with phase multipliers is analytic.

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

**Scope.** The construction on $L^2(S^2)$, the finite walk identities of Lemmas S38.2–3, and the verification of the operator estimates in §§S38.6–11 remain analytic. In particular the formal statement does not characterize the heat family by a generator or derive the harmonic estimates. The conclusion is sequential. Uniformity on compact parameter sets, odd total length, endpoint or vorticity insertions, and angular integration lie outside these five statements. The separate fixed-angle result from the archive is retained in the proof module.

## Reproduction and provenance

The project uses Lean and Mathlib 4.37.1. With Git and elan installed, run the following from the repository root.

```sh
lake exe cache get
lake build Challenge Solution
lake env lean Examples/Scalar.lean
```

[Examples/Scalar.lean](Examples/Scalar.lean) instantiates the hypotheses on the complex line with identity operators and a genuine scalar trace. It takes $N=2(n+1)$, $m=n+1$ and $\delta=1/\sqrt N$, so the separation alternates between even and odd. This checks that the assumptions can hold together. The example is independent of the proof of the general theorem.

The five `sorry` bodies in the independent Challenge are intentional comparison targets. The solution and its dependencies contain no proof holes. [comparator.json](comparator.json) allows only `propext`, `Classical.choice` and `Quot.sound`. On Linux with bubblewrap available, run the comparison in a fresh checkout.

```sh
lake comparator --config=comparator.json --paranoid
```

Alexander Migdal supplied the physical formulation and directed the work. The original Lean 4.19.0 development is in `lean/Pendulum.lean` in [revision 87 on Zenodo](https://zenodo.org/records/25692833). OpenAI Codex assisted with the original formalization and prepared this port, the new scaling and comparison proofs, and the scalar example. [formalization.yaml](formalization.yaml) records the scope and local checks. Distributed under the [Apache License 2.0](LICENSE).
