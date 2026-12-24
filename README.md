# Resolution of Simkin's Question on the Space of Queenons ($\Gamma = \Gamma'$)

Standalone Lean 4.35.0 formalization over Mathlib resolving the open question posed by Michael
Simkin in *The number of $n$-queens configurations*, *Advances in Mathematics* **427** (2023),
109127 ([DOI `10.1016/j.aim.2023.109127`](https://doi.org/10.1016/j.aim.2023.109127),
[`arXiv:2107.13460v3`](https://arxiv.org/abs/2107.13460), Section 2.1, Definitions 2.1–2.4 and
**Remark 2.7**, p. 6):

```lean
theorem SimkinQueenonClosure.queenons_eq_subUniformPermutons :
    Queenons = SubUniformPermutons
```

## Problem Statement (`Challenge.lean`)

On the continuum chessboard `BoardSquare = [-1/2, 1/2]²` equipped with the weak topology on Borel
probability measures (`MeasureTheory.ProbabilityMeasure BoardSquare`):

- **Permuton (`IsPermuton`, Definition 2.1):** a Borel probability measure assigning mass $b - a$
  to $[a, b] \times [-1/2, 1/2]$ and $[-1/2, 1/2] \times [a, b]$ for all
  $-1/2 \le a \le b \le 1/2$.
- **$N$-step permuton (`IsNStepPermuton`, Definition 2.1):** a permuton ($N \ge 1$) whose
  restriction to each open cell `gridCell N i j` ($\sigma_{i,j}^N$, Section 1.3) is a constant
  nonnegative multiple of two-dimensional Lebesgue measure `boardLebesgue`.
- **Sub-uniform diagonal marginals (`HasSubUniformDiagonals`, Definition 2.3):** both pushforwards
  along $(x, y) \mapsto y - x$ and $(x, y) \mapsto x + y$ assign mass at most $b - a$ to every
  closed interval $[a, b] \subseteq [-1, 1]$.
- **Step queenons (`StepQueenons`, $\tilde{\Gamma}$, Definition 2.4):** step permutons with
  sub-uniform diagonal marginals.
- **Queenons (`Queenons`, $\Gamma = \overline{\tilde{\Gamma}}$, Definition 2.4):** the closure of
  `StepQueenons` in the weak topology.
- **`SubUniformPermutons` ($\Gamma'$, Remark 2.7):** the set of *all* permutons on
  $[-1/2, 1/2]^2$ with sub-uniform diagonal marginals.

In Remark 2.7, Simkin wrote that he did not know whether $\Gamma = \Gamma'$, specifically when
$\gamma \in \Gamma'$ is not absolutely continuous with respect to two-dimensional Lebesgue
measure. Combined externally with Simkin's Observation 2.5 and Theorem 2.11 (which identify
$\Gamma$ with the set of weak limits of empirical measures of $n$-queens configurations; cited
from Simkin's paper and not formalized here), `queenons_eq_subUniformPermutons` shows that the
weak limits of $n$-queens configurations are intrinsically characterized by uniform coordinate
marginals and sub-uniform diagonal marginals alone, with no additional obstruction for singular
measures.

## Proof Architecture (`SimkinQueenonClosureImpl/`)

All 5 internal modules under `SimkinQueenonClosureImpl/Results/SimkinQueenonClosure/` carry over
the exact transitive closure of `TruthMines.Results.SimkinQueenonClosure.Solution`:

1. **$\Gamma \subseteq \Gamma'$ and step-density infrastructure (`BoardMeasure.lean`):**
   - `isClosed_subUniformPermutons` and `queenons_subset_subUniformPermutons` prove weak closedness
     of $\Gamma'$ via the Portmanteau characterization on closed coordinate and diagonal strips
     with $(a - \delta, b + \delta)$ thickenings (Simkin, Observation 2.6).
   - `stepDensity` and `isNStepPermuton_stepDensity` construct an $N$-step permuton from a doubly
     stochastic $N \times N$ matrix, and `kappaMatrix` / `kappaDensity` formalize Simkin's
     $3 \times 3$ slack step queenon $\kappa$ (Observation 3.8, matrix
     `[[0.9, 1.2, 0.9], [1.2, 0.6, 1.2], [0.9, 1.2, 0.9]]`) with diagonal strip bounds
     $\le \frac{4}{5}(b - a)$ (`kappaDensity_plus_strip_le`, `kappaDensity_minus_strip_le`).
2. **Smoothing arbitrary (possibly singular) $\mu \in \Gamma'$ (`SmoothDensity.lean`):**
   - For $0 < \varepsilon \le 1/100$ and $\lambda = 1 - \varepsilon$, inset $\mu$ by $\lambda$,
     convolve the inset probability measure against the uniform box kernel on
     $[-\varepsilon/2, \varepsilon/2]^2$, scale that normalized convolution by $(1 - \varepsilon)^2$,
     and add the nonnegative product boundary correction $1 - \psi_\varepsilon(x)\psi_\varepsilon(y)$
     to restore total mass $1$ and exact uniform coordinate marginals:
     $$g_\varepsilon(x, y) = \bigl(1 - \psi_\varepsilon(x)\psi_\varepsilon(y)\bigr) + \frac{(1 - \varepsilon)^2}{\varepsilon^2}\,\mu\bigl(\mathrm{boxSet}(\varepsilon, x, y)\bigr)$$
     (`gVal`, `gDensity`).
   - Using `IsPermuton μ`, `abs_gVal_sub_le` establishes Lipschitz regularity with constant
     $3 / \varepsilon^2$, while `gDensity_row_integral` and `gDensity_col_integral` verify exact
     unit coordinate marginals.
   - Using `HasSubUniformDiagonals μ` and $1 - \psi_\varepsilon(x)\psi_\varepsilon(y) \le (1 - \psi_\varepsilon(x)) + (1 - \psi_\varepsilon(y))$,
     `gDensity_diag_strip_le` bounds both diagonal strip integrals of $g_\varepsilon$ by
     $((1 - \varepsilon) + 2\varepsilon)(b - a) = (1 + \varepsilon)(b - a)$.
3. **Slack mixing, grid discretization, and weak convergence (`GridDiscretization.lean`):**
   - Mixing $(1 - 6\varepsilon) g_\varepsilon + 6\varepsilon \kappa$ reduces the diagonal factor to
     $(1 - 6\varepsilon)(1 + \varepsilon) + 6\varepsilon \cdot \frac{4}{5} = 1 - \varepsilon/5 - 6\varepsilon^2$.
   - Averaging over a $(3m) \times (3m)$ grid with $m = \lceil 20 / \varepsilon^3 \rceil + 1$
     preserves $\kappa$ exactly on refined open $(3m)$-cells (`kappaDensity_eq_on_refined_cell`)
     while bounding the grid-averaging error by $\varepsilon / 10$ uniformly on open cells
     (`stepDensity_mixed_ae_close`).
   - `approxStepQueenon` and `approxStepQueenon_mem_stepQueenons` produce genuine $(3m)$-step
     queenons converging weakly to $\mu$ along $\varepsilon_n = 1 / (n + 100)$, proving
     `subUniformPermutons_subset_queenons`.
4. **Final assembly (`Solution.lean`):**
   - Combines both inclusions via `Set.Subset.antisymm` and bridges directly (by definitional
     equality) to the Mathlib-only `Challenge.lean` specification.

### Illustrative Singular Example (Expository Context, Not Formalized)

The space $\Gamma'$ contains genuinely singular measures—for instance, the continuum limit of
Pólya's modular $n$-queens configurations ($n \equiv \pm 1 \pmod 6$), defined as the pushforward of
1D Lebesgue measure on $[-1/2, 1/2]$ under $x \mapsto (x, 2x + 1/2)$ on $[-1/2, 0)$ and
$x \mapsto (x, 2x - 1/2)$ on $[0, 1/2]$. It is supported on two line segments of 2D Lebesgue
measure $0$ while satisfying exact uniform coordinate marginals and sub-uniform diagonal marginals.

## Building and Verification

Requires Lean `v4.35.0` (see `lean-toolchain`):

```bash
lake build Challenge Solution
```

`SimkinQueenonClosure.queenons_eq_subUniformPermutons` depends only on Lean's three standard axioms
(`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry` in the verified `Solution`
development (`Challenge.lean` contains only the deliberate Comparator theorem placeholder), zero
`native_decide`, and zero `_private` constants in `Challenge.lean`.

## Provenance and License

Adapted from `tomato414941/truth-mines` (`TruthMines/Results/SimkinQueenonClosure` at commit
`892cb3b939c9643c57baeb2c02ef77e0f2cbc6a7`, PR `#1409`). Released under the MIT License (`LICENSE`).
