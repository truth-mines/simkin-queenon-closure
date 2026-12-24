module

public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-!
# Resolution of Simkin's Question on the Space of Queenons (`Γ = Γ'`)

In *The number of `n`-queens configurations*, *Advances in Mathematics* **427** (2023), 109127
(`arXiv:2107.13460v3`, Section 2.1, Definitions 2.1–2.4 and Remark 2.7), Michael Simkin defined the
space of *queenons* `Γ` on `[-1/2, 1/2]²` as the weak closure `closure StepQueenons` of the set
`StepQueenons` (`Γ̃`) of step permutons having sub-uniform diagonal marginals, and asked in
Remark 2.7 whether `Γ` coincides with the space `Γ'` (`SubUniformPermutons`) of *all* permutons on
`[-1/2, 1/2]²` having sub-uniform diagonal marginals—specifically when a permuton in `Γ'` is not
absolutely continuous with respect to two-dimensional Lebesgue measure.

This module states the exact equality `Queenons = SubUniformPermutons` (`Γ = Γ'`) on the space of
Borel probability measures on `[-1/2, 1/2]²` equipped with the weak topology. In Simkin's paper,
`Γ ⊆ Γ'` follows from weak closedness of `Γ'` (Observation 2.6) and `Γ' ⊆ Γ` is noted in Remark 2.7
for measures absolutely continuous with respect to Lebesgue measure (via Observation 3.8 and
Lemma 3.5 / Remark 3.10); the new mathematical content proved in `Solution.lean` is the general
inclusion `Γ' ⊆ Γ` without any absolute-continuity assumption (covering singular measures in `Γ'`).
-/

@[expose] public section

namespace SimkinQueenonClosureImpl.Results.SimkinQueenonClosure

open MeasureTheory Set
open scoped ENNReal NNReal

/-- The board coordinate interval `[-1/2, 1/2] ⊆ ℝ`. -/
abbrev BoardInterval : Set ℝ :=
  Set.Icc (-(1 / 2) : ℝ) (1 / 2)

/-- The continuum chessboard `[-1/2, 1/2]² ⊆ ℝ × ℝ`. -/
abbrev BoardSquare : Set (ℝ × ℝ) :=
  BoardInterval ×ˢ BoardInterval

/-- Two-dimensional Lebesgue measure restricted to `BoardSquare = [-1/2, 1/2]²`. -/
noncomputable def boardLebesgue : Measure BoardSquare :=
  (volume : Measure (ℝ × ℝ)).comap Subtype.val

/-- The open `(i, j)`-th cell `σ_{i, j}^N` (`0`-indexed `i, j : Fin N`) of the `N × N` grid on
`[-1/2, 1/2]²` (Simkin, Section 1.3, p. 4). -/
def gridCell (N : ℕ) (i j : Fin N) : Set BoardSquare :=
  {p : BoardSquare |
    ((i : ℝ) / (N : ℝ) - 1 / 2 < p.1.1 ∧ p.1.1 < ((i : ℝ) + 1) / (N : ℝ) - 1 / 2) ∧
    ((j : ℝ) / (N : ℝ) - 1 / 2 < p.1.2 ∧ p.1.2 < ((j : ℝ) + 1) / (N : ℝ) - 1 / 2)}

/-- A Borel probability measure `γ` on `[-1/2, 1/2]²` is a *permuton* if both coordinate marginals
are uniform on `[-1/2, 1/2]` (Simkin, Definition 2.1). -/
def IsPermuton (γ : ProbabilityMeasure BoardSquare) : Prop :=
  ∀ a b : ℝ, -(1 / 2) ≤ a → a ≤ b → b ≤ 1 / 2 →
    (γ : Measure BoardSquare) {p : BoardSquare | a ≤ p.1.1 ∧ p.1.1 ≤ b} =
      ENNReal.ofReal (b - a) ∧
    (γ : Measure BoardSquare) {p : BoardSquare | a ≤ p.1.2 ∧ p.1.2 ≤ b} =
      ENNReal.ofReal (b - a)

/-- For `N ≥ 1`, a permuton `γ` is an *`N`-step permuton* if on every open cell `σ_{i, j}^N` it has
constant density with respect to two-dimensional Lebesgue measure (Simkin, Definition 2.1). -/
def IsNStepPermuton (N : ℕ) (γ : ProbabilityMeasure BoardSquare) : Prop :=
  0 < N ∧ IsPermuton γ ∧
    ∀ i j : Fin N, ∃ c : ℝ≥0,
      (γ : Measure BoardSquare).restrict (gridCell N i j) =
        (c : ℝ≥0∞) • boardLebesgue.restrict (gridCell N i j)

/-- A *step permuton* is an `N`-step permuton for some `N ≥ 1` (Simkin, Definition 2.1). -/
def IsStepPermuton (γ : ProbabilityMeasure BoardSquare) : Prop :=
  ∃ N : ℕ, IsNStepPermuton N γ

/-- A Borel probability measure `μ` on `[-1/2, 1/2]²` has *sub-uniform diagonal marginals* if its
pushforwards along `(x, y) ↦ y - x` and `(x, y) ↦ x + y` assign mass at most `b - a` to every
closed interval `[a, b] ⊆ [-1, 1]` (Simkin, Definition 2.3). -/
def HasSubUniformDiagonals (μ : ProbabilityMeasure BoardSquare) : Prop :=
  ∀ a b : ℝ, -1 ≤ a → a ≤ b → b ≤ 1 →
    (μ : Measure BoardSquare)
        {p : BoardSquare | a ≤ p.1.2 - p.1.1 ∧ p.1.2 - p.1.1 ≤ b} ≤
      ENNReal.ofReal (b - a) ∧
    (μ : Measure BoardSquare)
        {p : BoardSquare | a ≤ p.1.1 + p.1.2 ∧ p.1.1 + p.1.2 ≤ b} ≤
      ENNReal.ofReal (b - a)

/-- The set `Γ̃` of *step queenons*: step permutons with sub-uniform diagonal marginals
(Simkin, Definition 2.4). -/
def StepQueenons : Set (ProbabilityMeasure BoardSquare) :=
  {γ | IsStepPermuton γ ∧ HasSubUniformDiagonals γ}

/-- The space `Γ = closure Γ̃` of *queenons*: the closure of `StepQueenons` in the weak topology on
Borel probability measures on `[-1/2, 1/2]²` (Simkin, Definition 2.4). -/
def Queenons : Set (ProbabilityMeasure BoardSquare) :=
  closure StepQueenons

/-- The space `Γ'` of all permutons on `[-1/2, 1/2]²` having sub-uniform diagonal marginals
(Simkin, Remark 2.7). -/
def SubUniformPermutons : Set (ProbabilityMeasure BoardSquare) :=
  {γ | IsPermuton γ ∧ HasSubUniformDiagonals γ}

/-- Affirmative resolution of Simkin's question (Remark 2.7 in *Adv. Math.* **427** (2023), 109127;
`arXiv:2107.13460v3`): the space `Γ` of queenons (weak closure of step queenons) equals the space
`Γ'` of all permutons with sub-uniform diagonal marginals, including those not absolutely
continuous with respect to Lebesgue measure. -/
def Claim.queenons_eq_subUniformPermutons : Prop :=
  Queenons = SubUniformPermutons

end SimkinQueenonClosureImpl.Results.SimkinQueenonClosure
