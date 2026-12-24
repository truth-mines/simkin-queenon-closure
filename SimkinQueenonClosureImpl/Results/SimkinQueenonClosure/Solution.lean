module

public import SimkinQueenonClosureImpl.Results.SimkinQueenonClosure.Statement
import SimkinQueenonClosureImpl.Results.SimkinQueenonClosure.GridDiscretization

/-!
# Proof of `Claim.queenons_eq_subUniformPermutons`

Resolves Michael Simkin's question (Remark 2.7 in *The number of `n`-queens configurations*,
*Advances in Mathematics* **427** (2023), 109127; `arXiv:2107.13460v3`, Section 2.1, p. 6) in the
affirmative: on `[-1/2, 1/2]²` equipped with the weak topology on Borel probability measures, the
space `Γ` (`Queenons`) of queenons—defined as the weak closure of step queenons—coincides with the
space `Γ'` (`SubUniformPermutons`) of all permutons having sub-uniform diagonal marginals,
including those not absolutely continuous with respect to Lebesgue measure.
-/

namespace SimkinQueenonClosureImpl.Results.SimkinQueenonClosure

/-- The space `Γ` of queenons (weak closure of step queenons) equals the space `Γ'` of all
permutons on `[-1/2, 1/2]²` with sub-uniform diagonal marginals (Simkin 2023, Remark 2.7). -/
public theorem queenons_eq_subUniformPermutons : Claim.queenons_eq_subUniformPermutons :=
  Set.Subset.antisymm queenons_subset_subUniformPermutons subUniformPermutons_subset_queenons

end SimkinQueenonClosureImpl.Results.SimkinQueenonClosure
