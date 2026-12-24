module

public import SimkinQueenonClosureImpl.Results.SimkinQueenonClosure.BoardMeasure

/-!
# Marginal-Preserving Box-Smoothed Density for Arbitrary Sub-Uniform Permutons

Given any `μ ∈ SubUniformPermutons` (possibly singular with respect to Lebesgue measure) and
`0 < ε ≤ 1 / 100`, `λ = 1 - ε`, this module constructs the explicit Lipschitz continuous density
`gDensity μ ε` on `BoardSquare = [-1/2, 1/2]²`:

`gVal μ ε (x, y) = (1 - psi ε x * psi ε y) + ((1 - ε)² / ε²) * μ (boxSet ε x y)`

and proves its Lipschitz regularity on `[-1/2, 1/2]²`, measurability, exact unit horizontal and
vertical marginals, `(1 + ε)(b - a)` diagonal strip upper bounds, and bounded-continuous
test-function comparison bounds against `μ`.
-/

@[expose] public section

namespace SimkinQueenonClosureImpl.Results.SimkinQueenonClosure

open MeasureTheory Set Filter
open scoped Topology ENNReal NNReal

/-! ## Section 1: Clamped `1`-D Window and Boundary Profile `psi` -/

noncomputable def winLo (ε x : ℝ) : ℝ :=
  max (-(1 / 2)) ((x - ε / 2) / (1 - ε))

noncomputable def winHi (ε x : ℝ) : ℝ :=
  min (1 / 2) ((x + ε / 2) / (1 - ε))

noncomputable def psi (ε x : ℝ) : ℝ :=
  ((1 - ε) / ε) * (winHi ε x - winLo ε x)

lemma winLo_bounds {ε x : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 100) (hx : x ∈ BoardInterval) :
    -(1 / 2) ≤ winLo ε x ∧ winLo ε x ≤ winHi ε x ∧ winHi ε x ≤ 1 / 2 := by
  rcases hx with ⟨hx1, hx2⟩
  have h1e : 0 < 1 - ε := by linarith
  refine ⟨le_max_left _ _, ?_, min_le_left _ _⟩
  dsimp [winLo, winHi]
  rw [max_le_iff, le_min_iff, le_min_iff]
  refine ⟨⟨by norm_num, ?_⟩, ⟨?_, ?_⟩⟩
  · rw [le_div_iff₀ h1e]; linarith
  · rw [div_le_iff₀ h1e]; linarith
  · rw [div_le_div_iff_of_pos_right h1e]; linarith

lemma winHi_sub_winLo_le {ε x : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 100) :
    winHi ε x - winLo ε x ≤ ε / (1 - ε) := by
  have h1e : 0 < 1 - ε := by linarith
  have hhi : winHi ε x ≤ (x + ε / 2) / (1 - ε) := min_le_right _ _
  have hlo : (x - ε / 2) / (1 - ε) ≤ winLo ε x := le_max_right _ _
  have hdiff : (x + ε / 2) / (1 - ε) - (x - ε / 2) / (1 - ε) = ε / (1 - ε) := by
    field_simp [h1e.ne']; ring
  linarith

lemma psi_nonneg_le_one {ε x : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 100) (hx : x ∈ BoardInterval) :
    0 ≤ psi ε x ∧ psi ε x ≤ 1 := by
  have h1e : 0 < 1 - ε := by linarith
  have hw := winLo_bounds hε0 hε1 hx
  have hsub_nn : 0 ≤ winHi ε x - winLo ε x := sub_nonneg.mpr hw.2.1
  have hsub_le := winHi_sub_winLo_le (x := x) hε0 hε1
  dsimp [psi]
  constructor
  · exact mul_nonneg (div_nonneg h1e.le hε0.le) hsub_nn
  · calc
      ((1 - ε) / ε) * (winHi ε x - winLo ε x)
          ≤ ((1 - ε) / ε) * (ε / (1 - ε)) :=
            mul_le_mul_of_nonneg_left hsub_le (div_nonneg h1e.le hε0.le)
      _ = 1 := by field_simp [hε0.ne', h1e.ne']

lemma abs_winLo_sub_le {ε x x' : ℝ} (hε1 : ε ≤ 1 / 100) :
    |winLo ε x - winLo ε x'| ≤ |x - x'| / (1 - ε) := by
  have h1e : 0 < 1 - ε := by linarith
  dsimp [winLo]
  have hmax : ∀ c a b : ℝ, |max c a - max c b| ≤ |a - b| := by
    intro c a b
    rw [abs_le]
    have h1 : max c a - max c b ≤ |a - b| := by
      rcases le_total c a with hca | hac
      · rw [max_eq_right hca]
        have hcb : b ≤ max c b := le_max_right _ _
        linarith [le_abs_self (a - b)]
      · rw [max_eq_left hac]
        have hcc : c ≤ max c b := le_max_left _ _
        linarith [abs_nonneg (a - b)]
    have h2 : -(max c a - max c b) ≤ |a - b| := by
      rcases le_total c b with hcb | hbc
      · rw [max_eq_right hcb]
        have hca : a ≤ max c a := le_max_right _ _
        linarith [neg_le_abs (a - b)]
      · rw [max_eq_left hbc]
        have hcc : c ≤ max c a := le_max_left _ _
        linarith [abs_nonneg (a - b)]
    exact ⟨by linarith, h1⟩
  refine (hmax _ _ _).trans ?_
  have heq : (x - ε / 2) / (1 - ε) - (x' - ε / 2) / (1 - ε) = (x - x') / (1 - ε) := by ring
  rw [heq, abs_div, abs_of_pos h1e]

lemma abs_winHi_sub_le {ε x x' : ℝ} (hε1 : ε ≤ 1 / 100) :
    |winHi ε x - winHi ε x'| ≤ |x - x'| / (1 - ε) := by
  have h1e : 0 < 1 - ε := by linarith
  dsimp [winHi]
  have hmin : ∀ c a b : ℝ, |min c a - min c b| ≤ |a - b| := by
    intro c a b
    rw [abs_le]
    have h1 : min c a - min c b ≤ |a - b| := by
      rcases le_total c b with hcb | hbc
      · rw [min_eq_left hcb]
        have hcc : min c a ≤ c := min_le_left _ _
        linarith [abs_nonneg (a - b)]
      · rw [min_eq_right hbc]
        have hca : min c a ≤ a := min_le_right _ _
        linarith [le_abs_self (a - b)]
    have h2 : -(min c a - min c b) ≤ |a - b| := by
      rcases le_total c a with hca | hac
      · rw [min_eq_left hca]
        have hcc : min c b ≤ c := min_le_left _ _
        linarith [abs_nonneg (a - b)]
      · rw [min_eq_right hac]
        have hcb : min c b ≤ b := min_le_right _ _
        linarith [neg_le_abs (a - b)]
    exact ⟨by linarith, h1⟩
  refine (hmin _ _ _).trans ?_
  have heq : (x + ε / 2) / (1 - ε) - (x' + ε / 2) / (1 - ε) = (x - x') / (1 - ε) := by ring
  rw [heq, abs_div, abs_of_pos h1e]

lemma abs_psi_sub_le {ε x x' : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 100) :
    |psi ε x - psi ε x'| ≤ (2 / ε) * |x - x'| := by
  have h1e : 0 < 1 - ε := by linarith
  have hrew : psi ε x - psi ε x' =
      ((1 - ε) / ε) * ((winHi ε x - winHi ε x') - (winLo ε x - winLo ε x')) := by
    dsimp [psi]; ring
  rw [hrew, abs_mul, abs_of_pos (div_pos h1e hε0)]
  have htri : |(winHi ε x - winHi ε x') - (winLo ε x - winLo ε x')| ≤
      |winHi ε x - winHi ε x'| + |winLo ε x - winLo ε x'| := abs_sub _ _
  have hsum : |winHi ε x - winHi ε x'| + |winLo ε x - winLo ε x'| ≤
      2 * (|x - x'| / (1 - ε)) := by
    linarith [abs_winHi_sub_le (x := x) (x' := x') hε1,
      abs_winLo_sub_le (x := x) (x' := x') hε1]
  calc
    ((1 - ε) / ε) * |(winHi ε x - winHi ε x') - (winLo ε x - winLo ε x')|
        ≤ ((1 - ε) / ε) * (2 * (|x - x'| / (1 - ε))) :=
          mul_le_mul_of_nonneg_left (htri.trans hsum) (div_nonneg h1e.le hε0.le)
    _ = (2 / ε) * |x - x'| := by field_simp [hε0.ne', h1e.ne']

lemma continuous_psi (ε : ℝ) : Continuous (psi ε) := by
  unfold psi winHi winLo
  fun_prop

lemma mem_win_iff_box {ε x u : ℝ} (hε1 : ε ≤ 1 / 100) (hu : u ∈ BoardInterval) :
    (winLo ε x ≤ u ∧ u ≤ winHi ε x) ↔
      ((1 - ε) * u - ε / 2 ≤ x ∧ x ≤ (1 - ε) * u + ε / 2) := by
  rcases hu with ⟨hu1, hu2⟩
  have h1e : 0 < 1 - ε := by linarith
  simp only [winLo, winHi, max_le_iff, le_min_iff, div_le_iff₀ h1e, le_div_iff₀ h1e]
  constructor
  · rintro ⟨⟨_, h1⟩, ⟨_, h2⟩⟩; exact ⟨by linarith, by linarith⟩
  · rintro ⟨h1, h2⟩; exact ⟨⟨hu1, by linarith⟩, ⟨hu2, by linarith⟩⟩

lemma box_interval_subset_boardInterval {ε u : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 100)
    (hu : u ∈ BoardInterval) :
    Set.Icc ((1 - ε) * u - ε / 2) ((1 - ε) * u + ε / 2) ⊆ BoardInterval := by
  rcases hu with ⟨hu1, hu2⟩
  have h1e : 0 < 1 - ε := by linarith
  intro x hx
  rcases hx with ⟨hx1, hx2⟩
  constructor <;> nlinarith

lemma lintegral_psi_boardInterval {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 100) :
    ∫⁻ x in BoardInterval, ENNReal.ofReal (psi ε x) ∂volume = ENNReal.ofReal (1 - ε) := by
  have h1e : 0 < 1 - ε := by linarith
  let K : ℝ → ℝ → ℝ≥0∞ := fun x u =>
    (Set.Icc ((1 - ε) * u - ε / 2) ((1 - ε) * u + ε / 2)).indicator (1 : ℝ → ℝ≥0∞) x
  have hK_meas : Measurable (Function.uncurry K) := by
    have heq : Function.uncurry K =
        {q : ℝ × ℝ | (1 - ε) * q.2 - ε / 2 ≤ q.1 ∧ q.1 ≤ (1 - ε) * q.2 + ε / 2}.indicator 1 := by
      ext ⟨x, u⟩; rfl
    rw [heq]
    refine measurable_one.indicator ?_
    have hc1 : Continuous (fun q : ℝ × ℝ => (1 - ε) * q.2 - ε / 2) := by fun_prop
    have hc2 : Continuous (fun q : ℝ × ℝ => (1 - ε) * q.2 + ε / 2) := by fun_prop
    exact ((isClosed_le hc1 continuous_fst).inter (isClosed_le continuous_fst hc2)).measurableSet
  have hslice_u : ∀ x ∈ BoardInterval,
      ∫⁻ u in BoardInterval, K x u ∂volume = ENNReal.ofReal (winHi ε x - winLo ε x) := by
    intro x hx
    have hw := winLo_bounds hε0 hε1 hx
    have hsub : Set.Icc (winLo ε x) (winHi ε x) ⊆ BoardInterval :=
      fun u hu => ⟨hw.1.trans hu.1, hu.2.trans hw.2.2⟩
    have hcongr : ∀ u ∈ BoardInterval,
        K x u = (Set.Icc (winLo ε x) (winHi ε x)).indicator (1 : ℝ → ℝ≥0∞) u := by
      intro u hu
      dsimp [K]
      by_cases hxu : u ∈ Set.Icc (winLo ε x) (winHi ε x)
      · have hbox : x ∈ Set.Icc ((1 - ε) * u - ε / 2) ((1 - ε) * u + ε / 2) :=
          (mem_win_iff_box hε1 hu).mp hxu
        rw [indicator_of_mem hbox, indicator_of_mem hxu]; rfl
      · have hbox : x ∉ Set.Icc ((1 - ε) * u - ε / 2) ((1 - ε) * u + ε / 2) :=
          fun h => hxu ((mem_win_iff_box hε1 hu).mpr h)
        rw [indicator_of_notMem hbox, indicator_of_notMem hxu]
    rw [setLIntegral_congr_fun measurableSet_boardInterval (fun u hu => hcongr u hu),
      lintegral_indicator measurableSet_Icc, Measure.restrict_restrict measurableSet_Icc,
      inter_eq_self_of_subset_left hsub, ← lintegral_indicator measurableSet_Icc,
      lintegral_indicator_one measurableSet_Icc, Real.volume_Icc]
  have hslice_x : ∀ u ∈ BoardInterval,
      ∫⁻ x in BoardInterval, K x u ∂volume = ENNReal.ofReal ε := by
    intro u hu
    dsimp [K]
    rw [lintegral_indicator measurableSet_Icc, Measure.restrict_restrict measurableSet_Icc,
      inter_eq_self_of_subset_left (box_interval_subset_boardInterval hε0 hε1 hu),
      ← lintegral_indicator measurableSet_Icc, lintegral_indicator_one measurableSet_Icc,
      Real.volume_Icc]
    congr 1; ring
  have hdouble :
      ∫⁻ x in BoardInterval, ENNReal.ofReal (winHi ε x - winLo ε x) ∂volume =
        ENNReal.ofReal ε := by
    rw [← setLIntegral_congr_fun measurableSet_boardInterval (fun x hx => hslice_u x hx),
      lintegral_lintegral_swap hK_meas.aemeasurable,
      setLIntegral_congr_fun measurableSet_boardInterval (fun u hu => hslice_x u hu),
      lintegral_const, Measure.restrict_apply_univ, volume_boardInterval, mul_one]
  have hpsi_rew : ∀ x ∈ BoardInterval,
      ENNReal.ofReal (psi ε x) =
        ENNReal.ofReal ((1 - ε) / ε) * ENNReal.ofReal (winHi ε x - winLo ε x) := by
    intro x _
    dsimp [psi]
    exact ENNReal.ofReal_mul (div_nonneg h1e.le hε0.le)
  rw [setLIntegral_congr_fun measurableSet_boardInterval (fun x hx => hpsi_rew x hx),
    lintegral_const_mul _ (by dsimp [winHi, winLo]; fun_prop), hdouble,
    ← ENNReal.ofReal_mul (div_nonneg h1e.le hε0.le), div_mul_cancel₀ _ hε0.ne']

lemma lintegral_one_sub_psi_boardInterval {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 100) :
    ∫⁻ x in BoardInterval, ENNReal.ofReal (1 - psi ε x) ∂volume = ENNReal.ofReal ε := by
  have h1e : 0 < 1 - ε := by linarith
  have hsum :
      (∫⁻ x in BoardInterval, ENNReal.ofReal (psi ε x) ∂volume) +
        (∫⁻ x in BoardInterval, ENNReal.ofReal (1 - psi ε x) ∂volume) = 1 := by
    have hm1 : Measurable (fun x : ℝ => ENNReal.ofReal (psi ε x)) :=
      ENNReal.measurable_ofReal.comp (continuous_psi ε).measurable
    rw [← lintegral_add_left hm1]
    have hcongr : ∀ x ∈ BoardInterval,
        ENNReal.ofReal (psi ε x) + ENNReal.ofReal (1 - psi ε x) = 1 := by
      intro x hx
      have hp := psi_nonneg_le_one hε0 hε1 hx
      rw [← ENNReal.ofReal_add hp.1 (sub_nonneg.mpr hp.2)]
      norm_num
    rw [setLIntegral_congr_fun measurableSet_boardInterval (fun x hx => hcongr x hx),
      lintegral_const, Measure.restrict_apply_univ, volume_boardInterval, one_mul]
  rw [lintegral_psi_boardInterval hε0 hε1] at hsum
  have hrhs : (1 : ℝ≥0∞) = ENNReal.ofReal (1 - ε) + ENNReal.ofReal ε := by
    rw [← ENNReal.ofReal_add h1e.le hε0.le]; norm_num
  rw [hrhs] at hsum
  exact (ENNReal.add_right_inj ENNReal.ofReal_ne_top).mp hsum

/-! ## Section 2: Box-Smoothed Density `gDensity` and Its Lipschitz Regularity -/

def boxSet (ε x y : ℝ) : Set BoardSquare :=
  {p : BoardSquare |
    ((1 - ε) * p.1.1 - ε / 2 ≤ x ∧ x ≤ (1 - ε) * p.1.1 + ε / 2) ∧
    ((1 - ε) * p.1.2 - ε / 2 ≤ y ∧ y ≤ (1 - ε) * p.1.2 + ε / 2)}

lemma measurableSet_boxSet (ε x y : ℝ) : MeasurableSet (boxSet ε x y) := by
  have hcx : Continuous (fun p : BoardSquare => p.1.1) :=
    continuous_fst.comp continuous_subtype_val
  have hcy : Continuous (fun p : BoardSquare => p.1.2) :=
    continuous_snd.comp continuous_subtype_val
  have h1 : Continuous (fun p : BoardSquare => (1 - ε) * p.1.1 - ε / 2) := by fun_prop
  have h2 : Continuous (fun p : BoardSquare => (1 - ε) * p.1.1 + ε / 2) := by fun_prop
  have h3 : Continuous (fun p : BoardSquare => (1 - ε) * p.1.2 - ε / 2) := by fun_prop
  have h4 : Continuous (fun p : BoardSquare => (1 - ε) * p.1.2 + ε / 2) := by fun_prop
  exact (((isClosed_le h1 continuous_const).inter (isClosed_le continuous_const h2)).inter
    ((isClosed_le h3 continuous_const).inter (isClosed_le continuous_const h4))).measurableSet

noncomputable def phiVal (μ : ProbabilityMeasure BoardSquare) (ε : ℝ) (z : ℝ × ℝ) : ℝ :=
  (((1 - ε) ^ 2) / (ε ^ 2)) * ((μ (boxSet ε z.1 z.2) : ℝ≥0) : ℝ)

noncomputable def corrVal (ε : ℝ) (z : ℝ × ℝ) : ℝ :=
  if z ∈ BoardSquare then 1 - psi ε z.1 * psi ε z.2 else 0

noncomputable def gVal (μ : ProbabilityMeasure BoardSquare) (ε : ℝ) (z : ℝ × ℝ) : ℝ :=
  if z ∈ BoardSquare then (1 - psi ε z.1 * psi ε z.2) + phiVal μ ε z else 0

noncomputable def gDensity (μ : ProbabilityMeasure BoardSquare) (ε : ℝ) (z : ℝ × ℝ) : ℝ≥0 :=
  Real.toNNReal (gVal μ ε z)

lemma corrVal_nonneg {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 100) (z : ℝ × ℝ) :
    0 ≤ corrVal ε z := by
  dsimp [corrVal]
  split_ifs with hz
  · have h1 := psi_nonneg_le_one hε0 hε1 hz.1
    have h2 := psi_nonneg_le_one hε0 hε1 hz.2
    nlinarith
  · exact le_rfl

lemma phiVal_nonneg (μ : ProbabilityMeasure BoardSquare) {ε : ℝ} (hε0 : 0 < ε) (z : ℝ × ℝ) :
    0 ≤ phiVal μ ε z := by
  dsimp [phiVal]
  positivity

lemma gVal_nonneg (μ : ProbabilityMeasure BoardSquare) {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 100) (z : ℝ × ℝ) :
    0 ≤ gVal μ ε z := by
  dsimp [gVal]
  split_ifs with hz
  · have hc := corrVal_nonneg hε0 hε1 z
    have h1 := psi_nonneg_le_one hε0 hε1 hz.1
    have h2 := psi_nonneg_le_one hε0 hε1 hz.2
    have : 0 ≤ 1 - psi ε z.1 * psi ε z.2 := by nlinarith
    linarith [phiVal_nonneg μ hε0 z]
  · exact le_rfl

lemma coe_gDensity (μ : ProbabilityMeasure BoardSquare) {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 100) (z : ℝ × ℝ) :
    ((gDensity μ ε z : ℝ≥0) : ℝ) = gVal μ ε z :=
  Real.coe_toNNReal _ (gVal_nonneg μ hε0 hε1 z)

lemma ennreal_gDensity (μ : ProbabilityMeasure BoardSquare) {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 100) (z : ℝ × ℝ) :
    (gDensity μ ε z : ℝ≥0∞) = ENNReal.ofReal (gVal μ ε z) := by
  rw [← ENNReal.ofReal_coe_nnreal, coe_gDensity μ hε0 hε1 z]

private lemma boxSet_eq_win_rect {ε x y : ℝ} (hε1 : ε ≤ 1 / 100) :
    boxSet ε x y =
      {p : BoardSquare |
        (winLo ε x ≤ p.1.1 ∧ p.1.1 ≤ winHi ε x) ∧
        (winLo ε y ≤ p.1.2 ∧ p.1.2 ≤ winHi ε y)} := by
  ext p
  simp only [boxSet, mem_ofPred_eq]
  rw [mem_win_iff_box hε1 p.2.1, mem_win_iff_box hε1 p.2.2]

private lemma mu_boxSet_diff_fst_le {μ : ProbabilityMeasure BoardSquare} (hperm : IsPermuton μ)
    {ε x x' y : ℝ} (hε1 : ε ≤ 1 / 100) :
    |(μ (boxSet ε x y) : ℝ) - (μ (boxSet ε x' y) : ℝ)| ≤ |x - x'| / (1 - ε) := by
  have h1e : 0 < 1 - ε := by linarith
  have hmono : ∀ u v : ℝ, u ≤ v →
      (μ (boxSet ε v y) : ℝ) - (μ (boxSet ε u y) : ℝ) ≤ (v - u) / (1 - ε) ∧
      (μ (boxSet ε u y) : ℝ) - (μ (boxSet ε v y) : ℝ) ≤ (v - u) / (1 - ε) := by
    intro u v huv
    have hlo_le : winLo ε u ≤ winLo ε v := by
      dsimp [winLo]
      exact max_le_max_left _ (div_le_div_of_nonneg_right (by linarith) h1e.le)
    have hhi_le : winHi ε u ≤ winHi ε v := by
      dsimp [winHi]
      exact min_le_min_left _ (div_le_div_of_nonneg_right (by linarith) h1e.le)
    have hsub1 : boxSet ε v y ⊆
        boxSet ε u y ∪ {p : BoardSquare | winHi ε u ≤ p.1.1 ∧ p.1.1 ≤ winHi ε v} := by
      intro p hp
      rw [boxSet_eq_win_rect hε1] at hp ⊢
      by_cases hpu : p.1.1 ≤ winHi ε u
      · exact Or.inl ⟨⟨hlo_le.trans hp.1.1, hpu⟩, hp.2⟩
      · exact Or.inr ⟨le_of_not_ge hpu, hp.1.2⟩
    have hsub2 : boxSet ε u y ⊆
        boxSet ε v y ∪ {p : BoardSquare | winLo ε u ≤ p.1.1 ∧ p.1.1 ≤ winLo ε v} := by
      intro p hp
      rw [boxSet_eq_win_rect hε1] at hp ⊢
      by_cases hpv : winLo ε v ≤ p.1.1
      · exact Or.inl ⟨⟨hpv, hp.1.2.trans hhi_le⟩, hp.2⟩
      · exact Or.inr ⟨hp.1.1, le_of_not_ge hpv⟩
    have hb1 : ((μ {p : BoardSquare | winHi ε u ≤ p.1.1 ∧ p.1.1 ≤ winHi ε v} : ℝ≥0) : ℝ) ≤
        (v - u) / (1 - ε) := by
      have hm := (isPermuton_coord_clamped hperm hhi_le).1
      rw [← μ.ennreal_coeFn_eq_coeFn_toMeasure] at hm
      have hreal : ((μ {p : BoardSquare | winHi ε u ≤ p.1.1 ∧ p.1.1 ≤ winHi ε v} : ℝ≥0) : ℝ) ≤
          winHi ε v - winHi ε u := by
        have hof := ENNReal.toReal_mono ENNReal.ofReal_ne_top hm
        rwa [ENNReal.coe_toReal, ENNReal.toReal_ofReal (sub_nonneg.mpr hhi_le)] at hof
      have hlip := abs_winHi_sub_le (ε := ε) (x := v) (x' := u) hε1
      rw [abs_of_nonneg (sub_nonneg.mpr hhi_le), abs_of_nonneg (sub_nonneg.mpr huv)] at hlip
      exact hreal.trans hlip
    have hb2 : ((μ {p : BoardSquare | winLo ε u ≤ p.1.1 ∧ p.1.1 ≤ winLo ε v} : ℝ≥0) : ℝ) ≤
        (v - u) / (1 - ε) := by
      have hm := (isPermuton_coord_clamped hperm hlo_le).1
      rw [← μ.ennreal_coeFn_eq_coeFn_toMeasure] at hm
      have hreal : ((μ {p : BoardSquare | winLo ε u ≤ p.1.1 ∧ p.1.1 ≤ winLo ε v} : ℝ≥0) : ℝ) ≤
          winLo ε v - winLo ε u := by
        have hof := ENNReal.toReal_mono ENNReal.ofReal_ne_top hm
        rwa [ENNReal.coe_toReal, ENNReal.toReal_ofReal (sub_nonneg.mpr hlo_le)] at hof
      have hlip := abs_winLo_sub_le (ε := ε) (x := v) (x' := u) hε1
      rw [abs_of_nonneg (sub_nonneg.mpr hlo_le), abs_of_nonneg (sub_nonneg.mpr huv)] at hlip
      exact hreal.trans hlip
    have hu1 : μ (boxSet ε v y) ≤
        μ (boxSet ε u y) + μ {p : BoardSquare | winHi ε u ≤ p.1.1 ∧ p.1.1 ≤ winHi ε v} :=
      (μ.apply_mono hsub1).trans (μ.apply_union_le)
    have hu2 : μ (boxSet ε u y) ≤
        μ (boxSet ε v y) + μ {p : BoardSquare | winLo ε u ≤ p.1.1 ∧ p.1.1 ≤ winLo ε v} :=
      (μ.apply_mono hsub2).trans (μ.apply_union_le)
    have hu1' : (μ (boxSet ε v y) : ℝ) ≤
        (μ (boxSet ε u y) : ℝ) +
          (μ {p : BoardSquare | winHi ε u ≤ p.1.1 ∧ p.1.1 ≤ winHi ε v} : ℝ) := by
      exact_mod_cast hu1
    have hu2' : (μ (boxSet ε u y) : ℝ) ≤
        (μ (boxSet ε v y) : ℝ) +
          (μ {p : BoardSquare | winLo ε u ≤ p.1.1 ∧ p.1.1 ≤ winLo ε v} : ℝ) := by
      exact_mod_cast hu2
    exact ⟨by linarith, by linarith⟩
  rcases le_total x x' with hxx | hxx
  · rcases hmono x x' hxx with ⟨h1, h2⟩
    have habs : |x - x'| = x' - x := by rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hxx)]
    rw [habs, abs_le]
    exact ⟨by linarith, by linarith⟩
  · rcases hmono x' x hxx with ⟨h1, h2⟩
    have habs : |x - x'| = x - x' := abs_of_nonneg (sub_nonneg.mpr hxx)
    rw [habs, abs_le]
    exact ⟨by linarith, by linarith⟩

private lemma mu_boxSet_diff_snd_le {μ : ProbabilityMeasure BoardSquare} (hperm : IsPermuton μ)
    {ε x y y' : ℝ} (hε1 : ε ≤ 1 / 100) :
    |(μ (boxSet ε x y) : ℝ) - (μ (boxSet ε x y') : ℝ)| ≤ |y - y'| / (1 - ε) := by
  have h1e : 0 < 1 - ε := by linarith
  have hmono : ∀ u v : ℝ, u ≤ v →
      (μ (boxSet ε x v) : ℝ) - (μ (boxSet ε x u) : ℝ) ≤ (v - u) / (1 - ε) ∧
      (μ (boxSet ε x u) : ℝ) - (μ (boxSet ε x v) : ℝ) ≤ (v - u) / (1 - ε) := by
    intro u v huv
    have hlo_le : winLo ε u ≤ winLo ε v := by
      dsimp [winLo]
      exact max_le_max_left _ (div_le_div_of_nonneg_right (by linarith) h1e.le)
    have hhi_le : winHi ε u ≤ winHi ε v := by
      dsimp [winHi]
      exact min_le_min_left _ (div_le_div_of_nonneg_right (by linarith) h1e.le)
    have hsub1 : boxSet ε x v ⊆
        boxSet ε x u ∪ {p : BoardSquare | winHi ε u ≤ p.1.2 ∧ p.1.2 ≤ winHi ε v} := by
      intro p hp
      rw [boxSet_eq_win_rect hε1] at hp ⊢
      by_cases hpu : p.1.2 ≤ winHi ε u
      · exact Or.inl ⟨hp.1, ⟨hlo_le.trans hp.2.1, hpu⟩⟩
      · exact Or.inr ⟨le_of_not_ge hpu, hp.2.2⟩
    have hsub2 : boxSet ε x u ⊆
        boxSet ε x v ∪ {p : BoardSquare | winLo ε u ≤ p.1.2 ∧ p.1.2 ≤ winLo ε v} := by
      intro p hp
      rw [boxSet_eq_win_rect hε1] at hp ⊢
      by_cases hpv : winLo ε v ≤ p.1.2
      · exact Or.inl ⟨hp.1, ⟨hpv, hp.2.2.trans hhi_le⟩⟩
      · exact Or.inr ⟨hp.2.1, le_of_not_ge hpv⟩
    have hb1 : ((μ {p : BoardSquare | winHi ε u ≤ p.1.2 ∧ p.1.2 ≤ winHi ε v} : ℝ≥0) : ℝ) ≤
        (v - u) / (1 - ε) := by
      have hm := (isPermuton_coord_clamped hperm hhi_le).2
      rw [← μ.ennreal_coeFn_eq_coeFn_toMeasure] at hm
      have hreal : ((μ {p : BoardSquare | winHi ε u ≤ p.1.2 ∧ p.1.2 ≤ winHi ε v} : ℝ≥0) : ℝ) ≤
          winHi ε v - winHi ε u := by
        have hof := ENNReal.toReal_mono ENNReal.ofReal_ne_top hm
        rwa [ENNReal.coe_toReal, ENNReal.toReal_ofReal (sub_nonneg.mpr hhi_le)] at hof
      have hlip := abs_winHi_sub_le (ε := ε) (x := v) (x' := u) hε1
      rw [abs_of_nonneg (sub_nonneg.mpr hhi_le), abs_of_nonneg (sub_nonneg.mpr huv)] at hlip
      exact hreal.trans hlip
    have hb2 : ((μ {p : BoardSquare | winLo ε u ≤ p.1.2 ∧ p.1.2 ≤ winLo ε v} : ℝ≥0) : ℝ) ≤
        (v - u) / (1 - ε) := by
      have hm := (isPermuton_coord_clamped hperm hlo_le).2
      rw [← μ.ennreal_coeFn_eq_coeFn_toMeasure] at hm
      have hreal : ((μ {p : BoardSquare | winLo ε u ≤ p.1.2 ∧ p.1.2 ≤ winLo ε v} : ℝ≥0) : ℝ) ≤
          winLo ε v - winLo ε u := by
        have hof := ENNReal.toReal_mono ENNReal.ofReal_ne_top hm
        rwa [ENNReal.coe_toReal, ENNReal.toReal_ofReal (sub_nonneg.mpr hlo_le)] at hof
      have hlip := abs_winLo_sub_le (ε := ε) (x := v) (x' := u) hε1
      rw [abs_of_nonneg (sub_nonneg.mpr hlo_le), abs_of_nonneg (sub_nonneg.mpr huv)] at hlip
      exact hreal.trans hlip
    have hu1 : μ (boxSet ε x v) ≤
        μ (boxSet ε x u) + μ {p : BoardSquare | winHi ε u ≤ p.1.2 ∧ p.1.2 ≤ winHi ε v} :=
      (μ.apply_mono hsub1).trans (μ.apply_union_le)
    have hu2 : μ (boxSet ε x u) ≤
        μ (boxSet ε x v) + μ {p : BoardSquare | winLo ε u ≤ p.1.2 ∧ p.1.2 ≤ winLo ε v} :=
      (μ.apply_mono hsub2).trans (μ.apply_union_le)
    have hu1' : (μ (boxSet ε x v) : ℝ) ≤
        (μ (boxSet ε x u) : ℝ) +
          (μ {p : BoardSquare | winHi ε u ≤ p.1.2 ∧ p.1.2 ≤ winHi ε v} : ℝ) := by
      exact_mod_cast hu1
    have hu2' : (μ (boxSet ε x u) : ℝ) ≤
        (μ (boxSet ε x v) : ℝ) +
          (μ {p : BoardSquare | winLo ε u ≤ p.1.2 ∧ p.1.2 ≤ winLo ε v} : ℝ) := by
      exact_mod_cast hu2
    exact ⟨by linarith, by linarith⟩
  rcases le_total y y' with hyy | hyy
  · rcases hmono y y' hyy with ⟨h1, h2⟩
    have habs : |y - y'| = y' - y := by rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hyy)]
    rw [habs, abs_le]
    exact ⟨by linarith, by linarith⟩
  · rcases hmono y' y hyy with ⟨h1, h2⟩
    have habs : |y - y'| = y - y' := abs_of_nonneg (sub_nonneg.mpr hyy)
    rw [habs, abs_le]
    exact ⟨by linarith, by linarith⟩

lemma abs_phiVal_sub_le {μ : ProbabilityMeasure BoardSquare} (hperm : IsPermuton μ)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 100) (z w : ℝ × ℝ) :
    |phiVal μ ε z - phiVal μ ε w| ≤ (1 / (ε ^ 2)) * (|z.1 - w.1| + |z.2 - w.2|) := by
  have h1e : 0 < 1 - ε := by linarith
  have hsplit : phiVal μ ε z - phiVal μ ε w =
      (((1 - ε) ^ 2) / (ε ^ 2)) *
        (((μ (boxSet ε z.1 z.2) : ℝ) - (μ (boxSet ε w.1 z.2) : ℝ)) +
         ((μ (boxSet ε w.1 z.2) : ℝ) - (μ (boxSet ε w.1 w.2) : ℝ))) := by
    dsimp [phiVal]; ring
  rw [hsplit, abs_mul, abs_of_pos (by positivity)]
  have htri :
      |((μ (boxSet ε z.1 z.2) : ℝ) - (μ (boxSet ε w.1 z.2) : ℝ)) +
        ((μ (boxSet ε w.1 z.2) : ℝ) - (μ (boxSet ε w.1 w.2) : ℝ))| ≤
      (|z.1 - w.1| + |z.2 - w.2|) / (1 - ε) := by
    refine (abs_add_le _ _).trans ?_
    have h1 := mu_boxSet_diff_fst_le hperm (x := z.1) (x' := w.1) (y := z.2) hε1
    have h2 := mu_boxSet_diff_snd_le hperm (x := w.1) (y := z.2) (y' := w.2) hε1
    rw [add_div]
    linarith
  calc
    (((1 - ε) ^ 2) / (ε ^ 2)) *
        |((μ (boxSet ε z.1 z.2) : ℝ) - (μ (boxSet ε w.1 z.2) : ℝ)) +
          ((μ (boxSet ε w.1 z.2) : ℝ) - (μ (boxSet ε w.1 w.2) : ℝ))|
        ≤ (((1 - ε) ^ 2) / (ε ^ 2)) * ((|z.1 - w.1| + |z.2 - w.2|) / (1 - ε)) :=
          mul_le_mul_of_nonneg_left htri (by positivity)
    _ = ((1 - ε) / (ε ^ 2)) * (|z.1 - w.1| + |z.2 - w.2|) := by
          field_simp [hε0.ne', h1e.ne']
    _ ≤ (1 / (ε ^ 2)) * (|z.1 - w.1| + |z.2 - w.2|) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          rw [div_le_div_iff_of_pos_right (by positivity)]
          linarith

lemma abs_gVal_sub_le {μ : ProbabilityMeasure BoardSquare} (hperm : IsPermuton μ)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 100)
    {z w : ℝ × ℝ} (hz : z ∈ BoardSquare) (hw : w ∈ BoardSquare) :
    |gVal μ ε z - gVal μ ε w| ≤ (3 / (ε ^ 2)) * (|z.1 - w.1| + |z.2 - w.2|) := by
  have hgz : gVal μ ε z = (1 - psi ε z.1 * psi ε z.2) + phiVal μ ε z := by
    dsimp [gVal]; split_ifs; rfl
  have hgw : gVal μ ε w = (1 - psi ε w.1 * psi ε w.2) + phiVal μ ε w := by
    dsimp [gVal]; split_ifs; rfl
  rw [hgz, hgw]
  have hrew : ((1 - psi ε z.1 * psi ε z.2) + phiVal μ ε z) -
      ((1 - psi ε w.1 * psi ε w.2) + phiVal μ ε w) =
      -((psi ε z.1 - psi ε w.1) * psi ε z.2 + psi ε w.1 * (psi ε z.2 - psi ε w.2)) +
        (phiVal μ ε z - phiVal μ ε w) := by ring
  rw [hrew]
  refine (abs_add_le _ _).trans ?_
  rw [abs_neg]
  have hpz2 := psi_nonneg_le_one hε0 hε1 hz.2
  have hpw1 := psi_nonneg_le_one hε0 hε1 hw.1
  have hcorr :
      |(psi ε z.1 - psi ε w.1) * psi ε z.2 + psi ε w.1 * (psi ε z.2 - psi ε w.2)| ≤
        (2 / (ε ^ 2)) * (|z.1 - w.1| + |z.2 - w.2|) := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg hpz2.1, abs_of_nonneg hpw1.1]
    have h1 : |psi ε z.1 - psi ε w.1| * psi ε z.2 ≤ (2 / ε) * |z.1 - w.1| := by
      calc
        |psi ε z.1 - psi ε w.1| * psi ε z.2
            ≤ |psi ε z.1 - psi ε w.1| * 1 :=
              mul_le_mul_of_nonneg_left hpz2.2 (abs_nonneg _)
        _ = |psi ε z.1 - psi ε w.1| := mul_one _
        _ ≤ (2 / ε) * |z.1 - w.1| := abs_psi_sub_le hε0 hε1
    have h2 : psi ε w.1 * |psi ε z.2 - psi ε w.2| ≤ (2 / ε) * |z.2 - w.2| := by
      calc
        psi ε w.1 * |psi ε z.2 - psi ε w.2|
            ≤ 1 * |psi ε z.2 - psi ε w.2| :=
              mul_le_mul_of_nonneg_right hpw1.2 (abs_nonneg _)
        _ = |psi ε z.2 - psi ε w.2| := one_mul _
        _ ≤ (2 / ε) * |z.2 - w.2| := abs_psi_sub_le hε0 hε1
    have h2e : 2 / ε ≤ 2 / (ε ^ 2) := by
      rw [div_le_div_iff₀ hε0 (by positivity)]
      nlinarith
    have hnonneg : 0 ≤ |z.1 - w.1| + |z.2 - w.2| := by positivity
    calc
      |psi ε z.1 - psi ε w.1| * psi ε z.2 + psi ε w.1 * |psi ε z.2 - psi ε w.2|
          ≤ (2 / ε) * (|z.1 - w.1| + |z.2 - w.2|) := by linarith
      _ ≤ (2 / (ε ^ 2)) * (|z.1 - w.1| + |z.2 - w.2|) :=
          mul_le_mul_of_nonneg_right h2e hnonneg
  have hphi := abs_phiVal_sub_le hperm hε0 hε1 z w
  calc
    |(psi ε z.1 - psi ε w.1) * psi ε z.2 + psi ε w.1 * (psi ε z.2 - psi ε w.2)| +
        |phiVal μ ε z - phiVal μ ε w|
        ≤ (2 / (ε ^ 2)) * (|z.1 - w.1| + |z.2 - w.2|) +
            (1 / (ε ^ 2)) * (|z.1 - w.1| + |z.2 - w.2|) := add_le_add hcorr hphi
    _ = (3 / (ε ^ 2)) * (|z.1 - w.1| + |z.2 - w.2|) := by ring

lemma continuous_phiVal {μ : ProbabilityMeasure BoardSquare} (hperm : IsPermuton μ)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 100) :
    Continuous (phiVal μ ε) := by
  rw [Metric.continuous_iff]
  intro w δ hδ
  have hC : 0 < 2 / (ε ^ 2) := by positivity
  refine ⟨δ / (2 / (ε ^ 2)), div_pos hδ hC, fun z hzw => ?_⟩
  rw [Real.dist_eq]
  have hdist1 : |z.1 - w.1| ≤ dist z w := le_max_left _ _
  have hdist2 : |z.2 - w.2| ≤ dist z w := le_max_right _ _
  calc
    |phiVal μ ε z - phiVal μ ε w|
        ≤ (1 / (ε ^ 2)) * (|z.1 - w.1| + |z.2 - w.2|) :=
          abs_phiVal_sub_le hperm hε0 hε1 z w
    _ ≤ (2 / (ε ^ 2)) * dist z w := by
          have : |z.1 - w.1| + |z.2 - w.2| ≤ 2 * dist z w := by linarith
          calc
            (1 / (ε ^ 2)) * (|z.1 - w.1| + |z.2 - w.2|)
                ≤ (1 / (ε ^ 2)) * (2 * dist z w) :=
                  mul_le_mul_of_nonneg_left this (by positivity)
            _ = (2 / (ε ^ 2)) * dist z w := by ring
    _ < (2 / (ε ^ 2)) * (δ / (2 / (ε ^ 2))) := mul_lt_mul_of_pos_left hzw hC
    _ = δ := mul_div_cancel₀ _ hC.ne'

lemma measurable_gDensity {μ : ProbabilityMeasure BoardSquare} (hperm : IsPermuton μ)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 100) :
    Measurable (gDensity μ ε) := by
  have hg : gVal μ ε =
      BoardSquare.indicator (fun z => (1 - psi ε z.1 * psi ε z.2) + phiVal μ ε z) := by
    ext z; dsimp [gVal, Set.indicator]; split_ifs <;> rfl
  have hcont : Continuous (fun z : ℝ × ℝ => (1 - psi ε z.1 * psi ε z.2) + phiVal μ ε z) := by
    have h1 : Continuous (fun z : ℝ × ℝ => psi ε z.1) := (continuous_psi ε).comp continuous_fst
    have h2 : Continuous (fun z : ℝ × ℝ => psi ε z.2) := (continuous_psi ε).comp continuous_snd
    have h3 := continuous_phiVal hperm hε0 hε1
    fun_prop
  have hm_g : Measurable (gVal μ ε) := by
    rw [hg]
    exact hcont.measurable.indicator measurableSet_boardSquare
  exact measurable_real_toNNReal.comp hm_g

/-! ## Section 3: Exact Coordinate Marginals, Diagonal Strip Bounds, and Weak-Convergence Bounds -/

private lemma measurable_boxIndicator_uncurry (ε : ℝ) :
    Measurable fun q : (ℝ × ℝ) × BoardSquare =>
      (boxSet ε q.1.1 q.1.2).indicator (1 : BoardSquare → ℝ≥0∞) q.2 := by
  have heq : (fun q : (ℝ × ℝ) × BoardSquare =>
      (boxSet ε q.1.1 q.1.2).indicator (1 : BoardSquare → ℝ≥0∞) q.2) =
      {q : (ℝ × ℝ) × BoardSquare |
        ((1 - ε) * q.2.1.1 - ε / 2 ≤ q.1.1 ∧ q.1.1 ≤ (1 - ε) * q.2.1.1 + ε / 2) ∧
        ((1 - ε) * q.2.1.2 - ε / 2 ≤ q.1.2 ∧ q.1.2 ≤ (1 - ε) * q.2.1.2 + ε / 2)}.indicator 1 := by
    ext q; rfl
  rw [heq]
  have hqx : Continuous (fun q : (ℝ × ℝ) × BoardSquare => q.1.1) :=
    continuous_fst.comp continuous_fst
  have hqy : Continuous (fun q : (ℝ × ℝ) × BoardSquare => q.1.2) :=
    continuous_snd.comp continuous_fst
  have hpx : Continuous (fun q : (ℝ × ℝ) × BoardSquare => q.2.1.1) :=
    continuous_fst.comp (continuous_subtype_val.comp continuous_snd)
  have hpy : Continuous (fun q : (ℝ × ℝ) × BoardSquare => q.2.1.2) :=
    continuous_snd.comp (continuous_subtype_val.comp continuous_snd)
  have h1 : Continuous (fun q : (ℝ × ℝ) × BoardSquare => (1 - ε) * q.2.1.1 - ε / 2) := by fun_prop
  have h2 : Continuous (fun q : (ℝ × ℝ) × BoardSquare => (1 - ε) * q.2.1.1 + ε / 2) := by fun_prop
  have h3 : Continuous (fun q : (ℝ × ℝ) × BoardSquare => (1 - ε) * q.2.1.2 - ε / 2) := by fun_prop
  have h4 : Continuous (fun q : (ℝ × ℝ) × BoardSquare => (1 - ε) * q.2.1.2 + ε / 2) := by fun_prop
  refine measurable_one.indicator ?_
  exact (((isClosed_le h1 hqx).inter (isClosed_le hqx h2)).inter
    ((isClosed_le h3 hqy).inter (isClosed_le hqy h4))).measurableSet

lemma ennreal_phiVal (μ : ProbabilityMeasure BoardSquare) {ε : ℝ} (hε0 : 0 < ε) (z : ℝ × ℝ) :
    ENNReal.ofReal (phiVal μ ε z) =
      ENNReal.ofReal (((1 - ε) ^ 2) / (ε ^ 2)) * (μ : Measure BoardSquare) (boxSet ε z.1 z.2) := by
  dsimp [phiVal]
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_coe_nnreal,
    μ.ennreal_coeFn_eq_coeFn_toMeasure]

lemma gDensity_row_integral {μ : ProbabilityMeasure BoardSquare} (hperm : IsPermuton μ)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 100) {x : ℝ} (hx : x ∈ BoardInterval) :
    ∫⁻ y in BoardInterval, (gDensity μ ε (x, y) : ℝ≥0∞) ∂volume = 1 := by
  have h1e : 0 < 1 - ε := by linarith
  have hpx := psi_nonneg_le_one hε0 hε1 hx
  have hcongr : ∀ y ∈ BoardInterval,
      (gDensity μ ε (x, y) : ℝ≥0∞) =
        (ENNReal.ofReal (1 - psi ε x) +
          ENNReal.ofReal (psi ε x) * ENNReal.ofReal (1 - psi ε y)) +
        ENNReal.ofReal (phiVal μ ε (x, y)) := by
    intro y hy
    have hpy := psi_nonneg_le_one hε0 hε1 hy
    have hmem : (x, y) ∈ BoardSquare := ⟨hx, hy⟩
    rw [ennreal_gDensity μ hε0 hε1 (x, y)]
    have hg : gVal μ ε (x, y) = (1 - psi ε x * psi ε y) + phiVal μ ε (x, y) := by
      dsimp [gVal]; split_ifs; rfl
    rw [hg, ENNReal.ofReal_add (by nlinarith) (phiVal_nonneg μ hε0 (x, y))]
    congr 1
    have hsplit : 1 - psi ε x * psi ε y = (1 - psi ε x) + psi ε x * (1 - psi ε y) := by ring
    rw [hsplit, ENNReal.ofReal_add (sub_nonneg.mpr hpx.2)
      (mul_nonneg hpx.1 (sub_nonneg.mpr hpy.2)), ENNReal.ofReal_mul hpx.1]
  rw [setLIntegral_congr_fun measurableSet_boardInterval (fun y hy => hcongr y hy)]
  have hm_corr : Measurable (fun y : ℝ =>
      ENNReal.ofReal (1 - psi ε x) +
        ENNReal.ofReal (psi ε x) * ENNReal.ofReal (1 - psi ε y)) := by
    have hm_sub : Measurable (fun y : ℝ => ENNReal.ofReal (1 - psi ε y)) :=
      ENNReal.measurable_ofReal.comp (continuous_const.sub (continuous_psi ε)).measurable
    exact measurable_const.add (hm_sub.const_mul _)
  rw [lintegral_add_left hm_corr]
  have hcorr_int :
      (∫⁻ y in BoardInterval,
        (ENNReal.ofReal (1 - psi ε x) +
          ENNReal.ofReal (psi ε x) * ENNReal.ofReal (1 - psi ε y)) ∂volume) =
      ENNReal.ofReal (1 - (1 - ε) * psi ε x) := by
    have hm_sub : Measurable (fun y : ℝ => ENNReal.ofReal (1 - psi ε y)) :=
      ENNReal.measurable_ofReal.comp (continuous_const.sub (continuous_psi ε)).measurable
    rw [lintegral_add_left measurable_const, lintegral_const, Measure.restrict_apply_univ,
      volume_boardInterval, mul_one, lintegral_const_mul _ hm_sub,
      lintegral_one_sub_psi_boardInterval hε0 hε1, ← ENNReal.ofReal_mul hpx.1,
      ← ENNReal.ofReal_add (sub_nonneg.mpr hpx.2) (mul_nonneg hpx.1 hε0.le)]
    congr 1; ring
  have hphi_int :
      (∫⁻ y in BoardInterval, ENNReal.ofReal (phiVal μ ε (x, y)) ∂volume) =
      ENNReal.ofReal ((1 - ε) * psi ε x) := by
    simp_rw [ennreal_phiVal μ hε0]
    have hm_box : Measurable (fun y : ℝ => (μ : Measure BoardSquare) (boxSet ε x y)) := by
      have heq : (fun y : ℝ => (μ : Measure BoardSquare) (boxSet ε x y)) =
          fun y => ∫⁻ p : BoardSquare, (boxSet ε x y).indicator 1 p ∂(μ : Measure BoardSquare) := by
        ext y; exact (lintegral_indicator_one (measurableSet_boxSet ε x y)).symm
      rw [heq]
      exact Measurable.lintegral_prod_right'
        (f := fun yp : ℝ × BoardSquare => (boxSet ε x yp.1).indicator 1 yp.2)
        ((measurable_boxIndicator_uncurry ε).comp
          ((measurable_const.prodMk measurable_fst).prodMk measurable_snd))
    rw [lintegral_const_mul _ hm_box]
    have hswap :
        (∫⁻ y in BoardInterval, (μ : Measure BoardSquare) (boxSet ε x y) ∂volume) =
        ENNReal.ofReal ε * ENNReal.ofReal (winHi ε x - winLo ε x) := by
      have hexp : ∀ y : ℝ, (μ : Measure BoardSquare) (boxSet ε x y) =
          ∫⁻ p : BoardSquare, (boxSet ε x y).indicator 1 p ∂(μ : Measure BoardSquare) :=
        fun y => (lintegral_indicator_one (measurableSet_boxSet ε x y)).symm
      simp_rw [hexp]
      have hm_yp : Measurable (Function.uncurry fun (y : ℝ) (p : BoardSquare) =>
          (boxSet ε x y).indicator (1 : BoardSquare → ℝ≥0∞) p) :=
        (measurable_boxIndicator_uncurry ε).comp
          ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)
      rw [lintegral_lintegral_swap hm_yp.aemeasurable]
      have hw := winLo_bounds hε0 hε1 hx
      let Sx : Set BoardSquare := {p : BoardSquare | winLo ε x ≤ p.1.1 ∧ p.1.1 ≤ winHi ε x}
      have hSx_meas : MeasurableSet Sx :=
        ((isClosed_le continuous_const (continuous_fst.comp continuous_subtype_val)).inter
          (isClosed_le (continuous_fst.comp continuous_subtype_val) continuous_const)).measurableSet
      have hinner : ∀ p : BoardSquare,
          (∫⁻ y in BoardInterval, (boxSet ε x y).indicator (1 : BoardSquare → ℝ≥0∞) p ∂volume) =
          Sx.indicator (fun _ => ENNReal.ofReal ε) p := by
        intro p
        by_cases hp : p ∈ Sx
        · rw [indicator_of_mem hp]
          have hpx_box : (1 - ε) * p.1.1 - ε / 2 ≤ x ∧ x ≤ (1 - ε) * p.1.1 + ε / 2 :=
            (mem_win_iff_box hε1 p.2.1).mp hp
          have hy_eq : (fun y : ℝ => (boxSet ε x y).indicator (1 : BoardSquare → ℝ≥0∞) p) =
              (Set.Icc ((1 - ε) * p.1.2 - ε / 2) ((1 - ε) * p.1.2 + ε / 2)).indicator 1 := by
            ext y
            by_cases hy : y ∈ Set.Icc ((1 - ε) * p.1.2 - ε / 2) ((1 - ε) * p.1.2 + ε / 2)
            · have hbp : p ∈ boxSet ε x y := ⟨hpx_box, hy⟩
              rw [indicator_of_mem hbp, indicator_of_mem hy]; rfl
            · have hbp : p ∉ boxSet ε x y := fun h => hy h.2
              rw [indicator_of_notMem hbp, indicator_of_notMem hy]
          rw [hy_eq, lintegral_indicator measurableSet_Icc,
            Measure.restrict_restrict measurableSet_Icc,
            inter_eq_self_of_subset_left (box_interval_subset_boardInterval hε0 hε1 p.2.2),
            ← lintegral_indicator measurableSet_Icc, lintegral_indicator_one measurableSet_Icc,
            Real.volume_Icc]
          congr 1; ring
        · rw [indicator_of_notMem hp]
          have hy0 : (fun y : ℝ => (boxSet ε x y).indicator (1 : BoardSquare → ℝ≥0∞) p) = 0 := by
            ext y
            have hbp : p ∉ boxSet ε x y := fun h => hp ((mem_win_iff_box hε1 p.2.1).mpr h.1)
            rw [indicator_of_notMem hbp]; rfl
          rw [hy0]; exact lintegral_zero
      simp_rw [hinner]
      rw [lintegral_indicator hSx_meas, lintegral_const, Measure.restrict_apply_univ,
        (hperm (winLo ε x) (winHi ε x) hw.1 hw.2.1 hw.2.2).1]
    rw [hswap]
    have hw := winLo_bounds hε0 hε1 hx
    rw [← ENNReal.ofReal_mul hε0.le, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    dsimp [psi]
    field_simp [hε0.ne']
  rw [hcorr_int, hphi_int,
    ← ENNReal.ofReal_add (by nlinarith) (mul_nonneg h1e.le hpx.1)]
  norm_num

lemma gDensity_col_integral {μ : ProbabilityMeasure BoardSquare} (hperm : IsPermuton μ)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 100) {y : ℝ} (hy : y ∈ BoardInterval) :
    ∫⁻ x in BoardInterval, (gDensity μ ε (x, y) : ℝ≥0∞) ∂volume = 1 := by
  have h1e : 0 < 1 - ε := by linarith
  have hpy := psi_nonneg_le_one hε0 hε1 hy
  have hcongr : ∀ x ∈ BoardInterval,
      (gDensity μ ε (x, y) : ℝ≥0∞) =
        (ENNReal.ofReal (1 - psi ε y) +
          ENNReal.ofReal (psi ε y) * ENNReal.ofReal (1 - psi ε x)) +
        ENNReal.ofReal (phiVal μ ε (x, y)) := by
    intro x hx
    have hpx := psi_nonneg_le_one hε0 hε1 hx
    have hmem : (x, y) ∈ BoardSquare := ⟨hx, hy⟩
    rw [ennreal_gDensity μ hε0 hε1 (x, y)]
    have hg : gVal μ ε (x, y) = (1 - psi ε x * psi ε y) + phiVal μ ε (x, y) := by
      dsimp [gVal]; split_ifs; rfl
    rw [hg, ENNReal.ofReal_add (by nlinarith) (phiVal_nonneg μ hε0 (x, y))]
    congr 1
    have hsplit : 1 - psi ε x * psi ε y = (1 - psi ε y) + psi ε y * (1 - psi ε x) := by ring
    rw [hsplit, ENNReal.ofReal_add (sub_nonneg.mpr hpy.2)
      (mul_nonneg hpy.1 (sub_nonneg.mpr hpx.2)), ENNReal.ofReal_mul hpy.1]
  rw [setLIntegral_congr_fun measurableSet_boardInterval (fun x hx => hcongr x hx)]
  have hm_corr : Measurable (fun x : ℝ =>
      ENNReal.ofReal (1 - psi ε y) +
        ENNReal.ofReal (psi ε y) * ENNReal.ofReal (1 - psi ε x)) := by
    have hm_sub : Measurable (fun x : ℝ => ENNReal.ofReal (1 - psi ε x)) :=
      ENNReal.measurable_ofReal.comp (continuous_const.sub (continuous_psi ε)).measurable
    exact measurable_const.add (hm_sub.const_mul _)
  rw [lintegral_add_left hm_corr]
  have hcorr_int :
      (∫⁻ x in BoardInterval,
        (ENNReal.ofReal (1 - psi ε y) +
          ENNReal.ofReal (psi ε y) * ENNReal.ofReal (1 - psi ε x)) ∂volume) =
      ENNReal.ofReal (1 - (1 - ε) * psi ε y) := by
    have hm_sub : Measurable (fun x : ℝ => ENNReal.ofReal (1 - psi ε x)) :=
      ENNReal.measurable_ofReal.comp (continuous_const.sub (continuous_psi ε)).measurable
    rw [lintegral_add_left measurable_const, lintegral_const, Measure.restrict_apply_univ,
      volume_boardInterval, mul_one, lintegral_const_mul _ hm_sub,
      lintegral_one_sub_psi_boardInterval hε0 hε1, ← ENNReal.ofReal_mul hpy.1,
      ← ENNReal.ofReal_add (sub_nonneg.mpr hpy.2) (mul_nonneg hpy.1 hε0.le)]
    congr 1; ring
  have hphi_int :
      (∫⁻ x in BoardInterval, ENNReal.ofReal (phiVal μ ε (x, y)) ∂volume) =
      ENNReal.ofReal ((1 - ε) * psi ε y) := by
    simp_rw [ennreal_phiVal μ hε0]
    have hm_box : Measurable (fun x : ℝ => (μ : Measure BoardSquare) (boxSet ε x y)) := by
      have heq : (fun x : ℝ => (μ : Measure BoardSquare) (boxSet ε x y)) =
          fun x => ∫⁻ p : BoardSquare, (boxSet ε x y).indicator 1 p ∂(μ : Measure BoardSquare) := by
        ext x; exact (lintegral_indicator_one (measurableSet_boxSet ε x y)).symm
      rw [heq]
      exact Measurable.lintegral_prod_right'
        (f := fun xp : ℝ × BoardSquare => (boxSet ε xp.1 y).indicator 1 xp.2)
        ((measurable_boxIndicator_uncurry ε).comp
          ((measurable_fst.prodMk measurable_const).prodMk measurable_snd))
    rw [lintegral_const_mul _ hm_box]
    have hswap :
        (∫⁻ x in BoardInterval, (μ : Measure BoardSquare) (boxSet ε x y) ∂volume) =
        ENNReal.ofReal ε * ENNReal.ofReal (winHi ε y - winLo ε y) := by
      have hexp : ∀ x : ℝ, (μ : Measure BoardSquare) (boxSet ε x y) =
          ∫⁻ p : BoardSquare, (boxSet ε x y).indicator 1 p ∂(μ : Measure BoardSquare) :=
        fun x => (lintegral_indicator_one (measurableSet_boxSet ε x y)).symm
      simp_rw [hexp]
      have hm_xp : Measurable (Function.uncurry fun (x : ℝ) (p : BoardSquare) =>
          (boxSet ε x y).indicator (1 : BoardSquare → ℝ≥0∞) p) :=
        (measurable_boxIndicator_uncurry ε).comp
          ((measurable_fst.prodMk measurable_const).prodMk measurable_snd)
      rw [lintegral_lintegral_swap hm_xp.aemeasurable]
      have hw := winLo_bounds hε0 hε1 hy
      let Sy : Set BoardSquare := {p : BoardSquare | winLo ε y ≤ p.1.2 ∧ p.1.2 ≤ winHi ε y}
      have hSy_meas : MeasurableSet Sy :=
        ((isClosed_le continuous_const (continuous_snd.comp continuous_subtype_val)).inter
          (isClosed_le (continuous_snd.comp continuous_subtype_val) continuous_const)).measurableSet
      have hinner : ∀ p : BoardSquare,
          (∫⁻ x in BoardInterval, (boxSet ε x y).indicator (1 : BoardSquare → ℝ≥0∞) p ∂volume) =
          Sy.indicator (fun _ => ENNReal.ofReal ε) p := by
        intro p
        by_cases hp : p ∈ Sy
        · rw [indicator_of_mem hp]
          have hpy_box : (1 - ε) * p.1.2 - ε / 2 ≤ y ∧ y ≤ (1 - ε) * p.1.2 + ε / 2 :=
            (mem_win_iff_box hε1 p.2.2).mp hp
          have hx_eq : (fun x : ℝ => (boxSet ε x y).indicator (1 : BoardSquare → ℝ≥0∞) p) =
              (Set.Icc ((1 - ε) * p.1.1 - ε / 2) ((1 - ε) * p.1.1 + ε / 2)).indicator 1 := by
            ext x
            by_cases hx' : x ∈ Set.Icc ((1 - ε) * p.1.1 - ε / 2) ((1 - ε) * p.1.1 + ε / 2)
            · have hbp : p ∈ boxSet ε x y := ⟨hx', hpy_box⟩
              rw [indicator_of_mem hbp, indicator_of_mem hx']; rfl
            · have hbp : p ∉ boxSet ε x y := fun h => hx' h.1
              rw [indicator_of_notMem hbp, indicator_of_notMem hx']
          rw [hx_eq, lintegral_indicator measurableSet_Icc,
            Measure.restrict_restrict measurableSet_Icc,
            inter_eq_self_of_subset_left (box_interval_subset_boardInterval hε0 hε1 p.2.1),
            ← lintegral_indicator measurableSet_Icc, lintegral_indicator_one measurableSet_Icc,
            Real.volume_Icc]
          congr 1; ring
        · rw [indicator_of_notMem hp]
          have hx0 : (fun x : ℝ => (boxSet ε x y).indicator (1 : BoardSquare → ℝ≥0∞) p) = 0 := by
            ext x
            have hbp : p ∉ boxSet ε x y := fun h => hp ((mem_win_iff_box hε1 p.2.2).mpr h.2)
            rw [indicator_of_notMem hbp]; rfl
          rw [hx0]; exact lintegral_zero
      simp_rw [hinner]
      rw [lintegral_indicator hSy_meas, lintegral_const, Measure.restrict_apply_univ,
        (hperm (winLo ε y) (winHi ε y) hw.1 hw.2.1 hw.2.2).2]
    rw [hswap]
    have hw := winLo_bounds hε0 hε1 hy
    rw [← ENNReal.ofReal_mul hε0.le, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    dsimp [psi]
    field_simp [hε0.ne']
  rw [hcorr_int, hphi_int,
    ← ENNReal.ofReal_add (by nlinarith) (mul_nonneg h1e.le hpy.1)]
  norm_num

lemma slice_diag_volume_le (s x a b : ℝ) (hs : s = 1 ∨ s = -1) :
    ∫⁻ y in BoardInterval, (Set.Icc a b).indicator (1 : ℝ → ℝ≥0∞) (s * x + y) ∂volume ≤
      ENNReal.ofReal (b - a) ∧
    ∫⁻ y in BoardInterval, (Set.Icc a b).indicator (1 : ℝ → ℝ≥0∞) (s * y + x) ∂volume ≤
      ENNReal.ofReal (b - a) := by
  constructor
  · calc
      (∫⁻ y in BoardInterval, (Set.Icc a b).indicator (1 : ℝ → ℝ≥0∞) (s * x + y) ∂volume)
          ≤ ∫⁻ y : ℝ, (Set.Icc (a - s * x) (b - s * x)).indicator (1 : ℝ → ℝ≥0∞) y ∂volume := by
            rw [← lintegral_indicator measurableSet_boardInterval]
            refine lintegral_mono fun y => ?_
            by_cases hb : y ∈ BoardInterval
            · rw [indicator_of_mem hb]
              by_cases hy : s * x + y ∈ Set.Icc a b
              · have hy' : y ∈ Set.Icc (a - s * x) (b - s * x) :=
                  ⟨by linarith [hy.1], by linarith [hy.2]⟩
                rw [indicator_of_mem hy, indicator_of_mem hy']; rfl
              · rw [indicator_of_notMem hy]; exact bot_le
            · rw [indicator_of_notMem hb]; exact bot_le
      _ = ENNReal.ofReal (b - a) := by
            rw [lintegral_indicator_one measurableSet_Icc, Real.volume_Icc]
            congr 1; ring
  · rcases hs with rfl | rfl
    · calc
        (∫⁻ y in BoardInterval, (Set.Icc a b).indicator (1 : ℝ → ℝ≥0∞) (1 * y + x) ∂volume)
            ≤ ∫⁻ y : ℝ, (Set.Icc (a - x) (b - x)).indicator (1 : ℝ → ℝ≥0∞) y ∂volume := by
              rw [← lintegral_indicator measurableSet_boardInterval]
              refine lintegral_mono fun y => ?_
              by_cases hb : y ∈ BoardInterval
              · rw [indicator_of_mem hb]
                by_cases hy : 1 * y + x ∈ Set.Icc a b
                · have hy' : y ∈ Set.Icc (a - x) (b - x) :=
                    ⟨by linarith [hy.1], by linarith [hy.2]⟩
                  rw [indicator_of_mem hy, indicator_of_mem hy']; rfl
                · rw [indicator_of_notMem hy]; exact bot_le
              · rw [indicator_of_notMem hb]; exact bot_le
        _ = ENNReal.ofReal (b - a) := by
              rw [lintegral_indicator_one measurableSet_Icc, Real.volume_Icc]
              congr 1; ring
    · calc
        (∫⁻ y in BoardInterval, (Set.Icc a b).indicator (1 : ℝ → ℝ≥0∞) ((-1) * y + x) ∂volume)
            ≤ ∫⁻ y : ℝ, (Set.Icc (x - b) (x - a)).indicator (1 : ℝ → ℝ≥0∞) y ∂volume := by
              rw [← lintegral_indicator measurableSet_boardInterval]
              refine lintegral_mono fun y => ?_
              by_cases hb : y ∈ BoardInterval
              · rw [indicator_of_mem hb]
                by_cases hy : (-1) * y + x ∈ Set.Icc a b
                · have hy' : y ∈ Set.Icc (x - b) (x - a) :=
                    ⟨by linarith [hy.2], by linarith [hy.1]⟩
                  rw [indicator_of_mem hy, indicator_of_mem hy']; rfl
                · rw [indicator_of_notMem hy]; exact bot_le
              · rw [indicator_of_notMem hb]; exact bot_le
        _ = ENNReal.ofReal (b - a) := by
              rw [lintegral_indicator_one measurableSet_Icc, Real.volume_Icc]
              congr 1; ring

lemma boardLebesgue_diag_strip_le (s : ℝ) (hs : s = 1 ∨ s = -1) (a b : ℝ) :
    boardLebesgue {p : BoardSquare | a ≤ s * p.1.1 + p.1.2 ∧ s * p.1.1 + p.1.2 ≤ b} ≤
      ENNReal.ofReal (b - a) := by
  have hmeas : MeasurableSet
      {p : BoardSquare | a ≤ s * p.1.1 + p.1.2 ∧ s * p.1.1 + p.1.2 ≤ b} := by
    have hc : Continuous (fun p : BoardSquare => s * p.1.1 + p.1.2) :=
      (continuous_const.mul (continuous_fst.comp continuous_subtype_val)).add
        (continuous_snd.comp continuous_subtype_val)
    exact ((isClosed_le continuous_const hc).inter (isClosed_le hc continuous_const)).measurableSet
  rw [← lintegral_indicator_one hmeas]
  have hrew : (fun p : BoardSquare =>
      ({q : BoardSquare | a ≤ s * q.1.1 + q.1.2 ∧ s * q.1.1 + q.1.2 ≤ b}).indicator
        (1 : BoardSquare → ℝ≥0∞) p) =
      fun p => (Set.Icc a b).indicator (1 : ℝ → ℝ≥0∞) (s * p.1.1 + p.1.2) := by
    ext p
    by_cases hp : s * p.1.1 + p.1.2 ∈ Set.Icc a b
    · have hp' : p ∈ {q : BoardSquare | a ≤ s * q.1.1 + q.1.2 ∧ s * q.1.1 + q.1.2 ≤ b} := hp
      rw [indicator_of_mem hp', indicator_of_mem hp]; rfl
    · have hp' : p ∉ {q : BoardSquare | a ≤ s * q.1.1 + q.1.2 ∧ s * q.1.1 + q.1.2 ≤ b} := hp
      rw [indicator_of_notMem hp', indicator_of_notMem hp]
  rw [hrew, lintegral_boardLebesgue
    (H := fun z : ℝ × ℝ => (Set.Icc a b).indicator (1 : ℝ → ℝ≥0∞) (s * z.1 + z.2))
    ((measurable_one.indicator measurableSet_Icc).comp
      ((measurable_const.mul measurable_fst).add measurable_snd))]
  calc
    (∫⁻ x in BoardInterval,
        ∫⁻ y in BoardInterval, (Set.Icc a b).indicator (1 : ℝ → ℝ≥0∞) (s * x + y) ∂volume ∂volume)
        ≤ ∫⁻ _ in BoardInterval, ENNReal.ofReal (b - a) ∂volume :=
          lintegral_mono fun x => (slice_diag_volume_le s x a b hs).1
    _ = ENNReal.ofReal (b - a) := by
          rw [lintegral_const, Measure.restrict_apply_univ, volume_boardInterval, mul_one]

private lemma corrVal_diag_strip_le {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 100)
    (s : ℝ) (hs : s = 1 ∨ s = -1) {a b : ℝ} (hab : a ≤ b) :
    ∫⁻ z in BoardSquare,
        ENNReal.ofReal (corrVal ε z) *
          (Set.Icc a b).indicator (1 : ℝ → ℝ≥0∞) (s * z.1 + z.2) ∂volume ≤
      ENNReal.ofReal (2 * ε * (b - a)) := by
  have hba : 0 ≤ b - a := sub_nonneg.mpr hab
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
  change (∫⁻ z : ℝ × ℝ,
      ENNReal.ofReal (corrVal ε z) *
        (Set.Icc a b).indicator (1 : ℝ → ℝ≥0∞) (s * z.1 + z.2)
      ∂((volume.restrict BoardInterval).prod (volume.restrict BoardInterval))) ≤ _
  have hm_corr : Measurable (fun z : ℝ × ℝ => ENNReal.ofReal (corrVal ε z)) := by
    have heq : corrVal ε = BoardSquare.indicator (fun z => 1 - psi ε z.1 * psi ε z.2) := by
      ext z; dsimp [corrVal, Set.indicator]; split_ifs <;> rfl
    rw [heq]
    refine ENNReal.measurable_ofReal.comp (Measurable.indicator ?_ measurableSet_boardSquare)
    have h1 : Continuous (fun z : ℝ × ℝ => psi ε z.1) := (continuous_psi ε).comp continuous_fst
    have h2 : Continuous (fun z : ℝ × ℝ => psi ε z.2) := (continuous_psi ε).comp continuous_snd
    exact (continuous_const.sub (h1.mul h2)).measurable
  have hm_ind : Measurable (fun z : ℝ × ℝ =>
      (Set.Icc a b).indicator (1 : ℝ → ℝ≥0∞) (s * z.1 + z.2)) :=
    (measurable_one.indicator measurableSet_Icc).comp
      ((measurable_const.mul measurable_fst).add measurable_snd)
  rw [lintegral_prod (fun z : ℝ × ℝ => ENNReal.ofReal (corrVal ε z) * (Set.Icc a b).indicator (1 : ℝ → ℝ≥0∞) (s * z.1 + z.2)) (hm_corr.mul hm_ind).aemeasurable]
  have hbound_xy : ∀ x ∈ BoardInterval, ∀ y ∈ BoardInterval,
      ENNReal.ofReal (corrVal ε (x, y)) ≤
        ENNReal.ofReal (1 - psi ε x) + ENNReal.ofReal (1 - psi ε y) := by
    intro x hx y hy
    have hpx := psi_nonneg_le_one hε0 hε1 hx
    have hpy := psi_nonneg_le_one hε0 hε1 hy
    have hmem : (x, y) ∈ BoardSquare := ⟨hx, hy⟩
    have hc : corrVal ε (x, y) = 1 - psi ε x * psi ε y := by
      dsimp [corrVal]; split_ifs; rfl
    rw [hc, ← ENNReal.ofReal_add (sub_nonneg.mpr hpx.2) (sub_nonneg.mpr hpy.2)]
    refine ENNReal.ofReal_le_ofReal ?_
    nlinarith
  have hle_sum :
      (∫⁻ x in BoardInterval, ∫⁻ y in BoardInterval,
        ENNReal.ofReal (corrVal ε (x, y)) *
          (Set.Icc a b).indicator (1 : ℝ → ℝ≥0∞) (s * x + y) ∂volume ∂volume) ≤
      (∫⁻ x in BoardInterval,
        ENNReal.ofReal (1 - psi ε x) *
          (∫⁻ y in BoardInterval,
            (Set.Icc a b).indicator (1 : ℝ → ℝ≥0∞) (s * x + y) ∂volume) ∂volume) +
      (∫⁻ y in BoardInterval,
        ENNReal.ofReal (1 - psi ε y) *
          (∫⁻ x in BoardInterval,
            (Set.Icc a b).indicator (1 : ℝ → ℝ≥0∞) (s * x + y) ∂volume) ∂volume) := by
    have hm1 : Measurable (fun z : ℝ × ℝ =>
        ENNReal.ofReal (1 - psi ε z.1) *
          (Set.Icc a b).indicator (1 : ℝ → ℝ≥0∞) (s * z.1 + z.2)) :=
      (ENNReal.measurable_ofReal.comp
        ((continuous_const.sub ((continuous_psi ε).comp continuous_fst)).measurable)).mul hm_ind
    have hm2 : Measurable (fun z : ℝ × ℝ =>
        ENNReal.ofReal (1 - psi ε z.2) *
          (Set.Icc a b).indicator (1 : ℝ → ℝ≥0∞) (s * z.1 + z.2)) :=
      (ENNReal.measurable_ofReal.comp
        ((continuous_const.sub ((continuous_psi ε).comp continuous_snd)).measurable)).mul hm_ind
    calc
      (∫⁻ x in BoardInterval, ∫⁻ y in BoardInterval,
          ENNReal.ofReal (corrVal ε (x, y)) *
            (Set.Icc a b).indicator (1 : ℝ → ℝ≥0∞) (s * x + y) ∂volume ∂volume)
          ≤ ∫⁻ x in BoardInterval, ∫⁻ y in BoardInterval,
              (ENNReal.ofReal (1 - psi ε x) *
                (Set.Icc a b).indicator (1 : ℝ → ℝ≥0∞) (s * x + y) +
               ENNReal.ofReal (1 - psi ε y) *
                (Set.Icc a b).indicator (1 : ℝ → ℝ≥0∞) (s * x + y)) ∂volume ∂volume := by
            refine setLIntegral_mono' measurableSet_boardInterval fun x hx => ?_
            refine setLIntegral_mono' measurableSet_boardInterval fun y hy => ?_
            rw [← add_mul]
            exact mul_le_mul' (hbound_xy x hx y hy) le_rfl
      _ = (∫⁻ x in BoardInterval, ∫⁻ y in BoardInterval,
            ENNReal.ofReal (1 - psi ε x) *
              (Set.Icc a b).indicator (1 : ℝ → ℝ≥0∞) (s * x + y) ∂volume ∂volume) +
          (∫⁻ x in BoardInterval, ∫⁻ y in BoardInterval,
            ENNReal.ofReal (1 - psi ε y) *
              (Set.Icc a b).indicator (1 : ℝ → ℝ≥0∞) (s * x + y) ∂volume ∂volume) := by
            have h_in : ∀ x : ℝ,
                (∫⁻ y in BoardInterval,
                  (ENNReal.ofReal (1 - psi ε x) *
                    (Set.Icc a b).indicator (1 : ℝ → ℝ≥0∞) (s * x + y) +
                   ENNReal.ofReal (1 - psi ε y) *
                    (Set.Icc a b).indicator (1 : ℝ → ℝ≥0∞) (s * x + y)) ∂volume) =
                (∫⁻ y in BoardInterval,
                  ENNReal.ofReal (1 - psi ε x) *
                    (Set.Icc a b).indicator (1 : ℝ → ℝ≥0∞) (s * x + y) ∂volume) +
                (∫⁻ y in BoardInterval,
                  ENNReal.ofReal (1 - psi ε y) *
                    (Set.Icc a b).indicator (1 : ℝ → ℝ≥0∞) (s * x + y) ∂volume) := by
              intro x
              exact lintegral_add_left
                (hm1.comp (measurable_const.prodMk measurable_id)) _
            simp_rw [h_in]
            exact lintegral_add_left (Measurable.lintegral_prod_right' hm1) _
      _ = (∫⁻ x in BoardInterval,
            ENNReal.ofReal (1 - psi ε x) *
              (∫⁻ y in BoardInterval,
                (Set.Icc a b).indicator (1 : ℝ → ℝ≥0∞) (s * x + y) ∂volume) ∂volume) +
          (∫⁻ y in BoardInterval,
            ENNReal.ofReal (1 - psi ε y) *
              (∫⁻ x in BoardInterval,
                (Set.Icc a b).indicator (1 : ℝ → ℝ≥0∞) (s * x + y) ∂volume) ∂volume) := by
            congr 1
            · refine lintegral_congr fun x => ?_
              exact lintegral_const_mul _ (hm_ind.comp (measurable_const.prodMk measurable_id))
            · rw [lintegral_lintegral_swap hm2.aemeasurable]
              refine lintegral_congr fun y => ?_
              exact lintegral_const_mul _ (hm_ind.comp (measurable_id.prodMk measurable_const))
  refine hle_sum.trans ?_
  have hm_sub : Measurable (fun u : ℝ => ENNReal.ofReal (1 - psi ε u)) :=
    ENNReal.measurable_ofReal.comp (continuous_const.sub (continuous_psi ε)).measurable
  have hterm1 :
      (∫⁻ x in BoardInterval,
        ENNReal.ofReal (1 - psi ε x) *
          (∫⁻ y in BoardInterval,
            (Set.Icc a b).indicator (1 : ℝ → ℝ≥0∞) (s * x + y) ∂volume) ∂volume) ≤
      ENNReal.ofReal (ε * (b - a)) := by
    calc
      _ ≤ ∫⁻ x in BoardInterval,
            ENNReal.ofReal (1 - psi ε x) * ENNReal.ofReal (b - a) ∂volume :=
          lintegral_mono fun x => mul_le_mul' le_rfl (slice_diag_volume_le s x a b hs).1
      _ = ENNReal.ofReal ε * ENNReal.ofReal (b - a) := by
          rw [lintegral_mul_const _ hm_sub, lintegral_one_sub_psi_boardInterval hε0 hε1]
      _ = ENNReal.ofReal (ε * (b - a)) := (ENNReal.ofReal_mul hε0.le).symm
  have hterm2 :
      (∫⁻ y in BoardInterval,
        ENNReal.ofReal (1 - psi ε y) *
          (∫⁻ x in BoardInterval,
            (Set.Icc a b).indicator (1 : ℝ → ℝ≥0∞) (s * x + y) ∂volume) ∂volume) ≤
      ENNReal.ofReal (ε * (b - a)) := by
    calc
      _ ≤ ∫⁻ y in BoardInterval,
            ENNReal.ofReal (1 - psi ε y) * ENNReal.ofReal (b - a) ∂volume :=
          lintegral_mono fun y => mul_le_mul' le_rfl (slice_diag_volume_le s y a b hs).2
      _ = ENNReal.ofReal ε * ENNReal.ofReal (b - a) := by
          rw [lintegral_mul_const _ hm_sub, lintegral_one_sub_psi_boardInterval hε0 hε1]
      _ = ENNReal.ofReal (ε * (b - a)) := (ENNReal.ofReal_mul hε0.le).symm
  calc
    _ ≤ ENNReal.ofReal (ε * (b - a)) + ENNReal.ofReal (ε * (b - a)) := add_le_add hterm1 hterm2
    _ = ENNReal.ofReal (2 * ε * (b - a)) := by
        rw [← ENNReal.ofReal_add (mul_nonneg hε0.le hba) (mul_nonneg hε0.le hba)]
        congr 1; ring

private lemma phiVal_diag_strip_le {μ : ProbabilityMeasure BoardSquare}
    (hdiag : HasSubUniformDiagonals μ)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 100)
    (s : ℝ) (hs : s = 1 ∨ s = -1) {a b : ℝ} (hab : a ≤ b) :
    ∫⁻ z in BoardSquare,
        ENNReal.ofReal (phiVal μ ε z) *
          (Set.Icc a b).indicator (1 : ℝ → ℝ≥0∞) (s * z.1 + z.2) ∂volume ≤
      ENNReal.ofReal ((1 - ε) * (b - a)) := by
  have h1e : 0 < 1 - ε := by linarith
  have hba : 0 ≤ b - a := sub_nonneg.mpr hab
  simp_rw [ennreal_phiVal μ hε0]
  have hm_ind : Measurable (fun z : ℝ × ℝ =>
      (Set.Icc a b).indicator (1 : ℝ → ℝ≥0∞) (s * z.1 + z.2)) :=
    (measurable_one.indicator measurableSet_Icc).comp
      ((measurable_const.mul measurable_fst).add measurable_snd)
  have hexp : ∀ z : ℝ × ℝ,
      ENNReal.ofReal (((1 - ε) ^ 2) / (ε ^ 2)) * (μ : Measure BoardSquare) (boxSet ε z.1 z.2) *
        (Set.Icc a b).indicator (1 : ℝ → ℝ≥0∞) (s * z.1 + z.2) =
      ENNReal.ofReal (((1 - ε) ^ 2) / (ε ^ 2)) *
        ∫⁻ p : BoardSquare,
          (boxSet ε z.1 z.2).indicator (1 : BoardSquare → ℝ≥0∞) p *
            (Set.Icc a b).indicator (1 : ℝ → ℝ≥0∞) (s * z.1 + z.2)
          ∂(μ : Measure BoardSquare) := by
    intro z
    rw [mul_assoc, lintegral_mul_const _ (measurable_one.indicator (measurableSet_boxSet ε z.1 z.2)),
      lintegral_indicator_one (measurableSet_boxSet ε z.1 z.2)]
  simp_rw [hexp]
  have hm_joint : Measurable (fun zp : (ℝ × ℝ) × BoardSquare =>
      (boxSet ε zp.1.1 zp.1.2).indicator (1 : BoardSquare → ℝ≥0∞) zp.2 *
        (Set.Icc a b).indicator (1 : ℝ → ℝ≥0∞) (s * zp.1.1 + zp.1.2)) :=
    (measurable_boxIndicator_uncurry ε).mul (hm_ind.comp measurable_fst)
  rw [lintegral_const_mul _ (Measurable.lintegral_prod_right' hm_joint),
    lintegral_lintegral_swap hm_joint.aemeasurable]
  let Hbox : Set (ℝ × ℝ) := Set.Icc (-(ε / 2)) (ε / 2) ×ˢ Set.Icc (-(ε / 2)) (ε / 2)
  have hHbox_meas : MeasurableSet Hbox := measurableSet_Icc.prod measurableSet_Icc
  have hHbox_vol : volume Hbox = ENNReal.ofReal (ε ^ 2) := by
    dsimp [Hbox]
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc,
      ← ENNReal.ofReal_mul (by linarith)]
    congr 1; ring
  have htrans_p : ∀ p : BoardSquare,
      (∫⁻ z in BoardSquare,
        (boxSet ε z.1 z.2).indicator (1 : BoardSquare → ℝ≥0∞) p *
          (Set.Icc a b).indicator (1 : ℝ → ℝ≥0∞) (s * z.1 + z.2) ∂volume) =
      ∫⁻ h in Hbox,
        (Set.Icc a b).indicator (1 : ℝ → ℝ≥0∞)
          ((1 - ε) * (s * p.1.1 + p.1.2) + (s * h.1 + h.2)) ∂volume := by
    intro p
    let Rp : Set (ℝ × ℝ) :=
      Set.Icc ((1 - ε) * p.1.1 - ε / 2) ((1 - ε) * p.1.1 + ε / 2) ×ˢ
        Set.Icc ((1 - ε) * p.1.2 - ε / 2) ((1 - ε) * p.1.2 + ε / 2)
    have hRp_meas : MeasurableSet Rp := measurableSet_Icc.prod measurableSet_Icc
    have hRp_sub : Rp ⊆ BoardSquare :=
      Set.prod_mono (box_interval_subset_boardInterval hε0 hε1 p.2.1)
        (box_interval_subset_boardInterval hε0 hε1 p.2.2)
    have hrew_p : ∀ z : ℝ × ℝ,
        (boxSet ε z.1 z.2).indicator (1 : BoardSquare → ℝ≥0∞) p *
          (Set.Icc a b).indicator (1 : ℝ → ℝ≥0∞) (s * z.1 + z.2) =
        Rp.indicator (fun z => (Set.Icc a b).indicator (1 : ℝ → ℝ≥0∞) (s * z.1 + z.2)) z := by
      intro z
      by_cases hz : z ∈ Rp
      · have hpz : p ∈ boxSet ε z.1 z.2 := hz
        rw [indicator_of_mem hpz, indicator_of_mem hz]; simp
      · have hpz : p ∉ boxSet ε z.1 z.2 := hz
        rw [indicator_of_notMem hpz, indicator_of_notMem hz, zero_mul]
    simp_rw [hrew_p]
    rw [lintegral_indicator hRp_meas, Measure.restrict_restrict hRp_meas,
      inter_eq_self_of_subset_left hRp_sub, ← lintegral_indicator hRp_meas,
      ← lintegral_indicator hHbox_meas]
    let c : ℝ × ℝ := ((1 - ε) * p.1.1, (1 - ε) * p.1.2)
    let G : ℝ × ℝ → ℝ≥0∞ := fun h =>
      Hbox.indicator
        (fun h => (Set.Icc a b).indicator (1 : ℝ → ℝ≥0∞)
          ((1 - ε) * (s * p.1.1 + p.1.2) + (s * h.1 + h.2))) h
    have hshift : (fun z : ℝ × ℝ =>
        Rp.indicator (fun z => (Set.Icc a b).indicator (1 : ℝ → ℝ≥0∞) (s * z.1 + z.2)) z) =
        fun h => G ((-c) + h) := by
      ext z
      have hiff : (-c + z) ∈ Hbox ↔ z ∈ Rp := by
        simp only [Hbox, Rp, c, Prod.neg_mk, Prod.fst_add, Prod.snd_add, Set.mem_prod, Set.mem_Icc]
        constructor <;> intro h <;> constructor <;> constructor <;> linarith
      have halg : (1 - ε) * (s * p.1.1 + p.1.2) +
          (s * (-c + z).1 + (-c + z).2) = s * z.1 + z.2 := by
        dsimp [c]; ring
      dsimp only [G]
      by_cases hz : z ∈ Rp
      · have hh : (-c + z) ∈ Hbox := hiff.mpr hz
        rw [indicator_of_mem hz, indicator_of_mem hh, halg]
      · have hh : (-c + z) ∉ Hbox := fun h => hz (hiff.mp h)
        rw [indicator_of_notMem hz, indicator_of_notMem hh]
    rw [hshift, Measure.volume_eq_prod, lintegral_add_left_eq_self G (-c), ← Measure.volume_eq_prod]
  simp_rw [htrans_p]
  have hm_h : Measurable (fun ph : BoardSquare × (ℝ × ℝ) =>
      (Set.Icc a b).indicator (1 : ℝ → ℝ≥0∞)
        ((1 - ε) * (s * ph.1.1.1 + ph.1.1.2) + (s * ph.2.1 + ph.2.2))) := by
    refine (measurable_one.indicator measurableSet_Icc).comp ?_
    have h1 : Continuous (fun ph : BoardSquare × (ℝ × ℝ) =>
        (1 - ε) * (s * ph.1.1.1 + ph.1.1.2) + (s * ph.2.1 + ph.2.2)) := by
      have hp1 : Continuous (fun ph : BoardSquare × (ℝ × ℝ) => ph.1.1.1) :=
        continuous_fst.comp (continuous_subtype_val.comp continuous_fst)
      have hp2 : Continuous (fun ph : BoardSquare × (ℝ × ℝ) => ph.1.1.2) :=
        continuous_snd.comp (continuous_subtype_val.comp continuous_fst)
      have hh1 : Continuous (fun ph : BoardSquare × (ℝ × ℝ) => ph.2.1) :=
        continuous_fst.comp continuous_snd
      have hh2 : Continuous (fun ph : BoardSquare × (ℝ × ℝ) => ph.2.2) :=
        continuous_snd.comp continuous_snd
      fun_prop
    exact h1.measurable
  rw [lintegral_lintegral_swap hm_h.aemeasurable]
  have hdiag_h : ∀ h : ℝ × ℝ,
      (∫⁻ p : BoardSquare,
        (Set.Icc a b).indicator (1 : ℝ → ℝ≥0∞)
          ((1 - ε) * (s * p.1.1 + p.1.2) + (s * h.1 + h.2)) ∂(μ : Measure BoardSquare)) ≤
      ENNReal.ofReal ((b - a) / (1 - ε)) := by
    intro h
    let A : ℝ := (a - (s * h.1 + h.2)) / (1 - ε)
    let B : ℝ := (b - (s * h.1 + h.2)) / (1 - ε)
    have hAB : A ≤ B := div_le_div_of_nonneg_right (by linarith) h1e.le
    have hBA_len : B - A = (b - a) / (1 - ε) := by dsimp [A, B]; ring
    rcases hs with rfl | rfl
    · have hset : (fun p : BoardSquare =>
          (Set.Icc a b).indicator (1 : ℝ → ℝ≥0∞)
            ((1 - ε) * (1 * p.1.1 + p.1.2) + (1 * h.1 + h.2))) =
          ({p : BoardSquare | A ≤ p.1.1 + p.1.2 ∧ p.1.1 + p.1.2 ≤ B}).indicator 1 := by
        ext p
        have hiff : ((1 - ε) * (1 * p.1.1 + p.1.2) + (1 * h.1 + h.2) ∈ Set.Icc a b) ↔
            (A ≤ p.1.1 + p.1.2 ∧ p.1.1 + p.1.2 ≤ B) := by
          simp only [Set.mem_Icc, A, B, div_le_iff₀ h1e, le_div_iff₀ h1e]
          constructor <;> intro hp <;> constructor <;> linarith
        by_cases hp : (1 - ε) * (1 * p.1.1 + p.1.2) + (1 * h.1 + h.2) ∈ Set.Icc a b
        · have hp' : p ∈ {q : BoardSquare | A ≤ q.1.1 + q.1.2 ∧ q.1.1 + q.1.2 ≤ B} :=
            hiff.mp hp
          rw [indicator_of_mem hp, indicator_of_mem hp']; rfl
        · have hp' : p ∉ {q : BoardSquare | A ≤ q.1.1 + q.1.2 ∧ q.1.1 + q.1.2 ≤ B} :=
            fun h' => hp (hiff.mpr h')
          rw [indicator_of_notMem hp, indicator_of_notMem hp']
      have hmS : MeasurableSet {p : BoardSquare | A ≤ p.1.1 + p.1.2 ∧ p.1.1 + p.1.2 ≤ B} :=
        ((isClosed_le continuous_const
          ((continuous_fst.comp continuous_subtype_val).add
            (continuous_snd.comp continuous_subtype_val))).inter
         (isClosed_le
          ((continuous_fst.comp continuous_subtype_val).add
            (continuous_snd.comp continuous_subtype_val)) continuous_const)).measurableSet
      rw [hset, lintegral_indicator_one hmS, ← hBA_len]
      exact (subUniformPermutons_diag_clamped hdiag hAB).2
    · have hset : (fun p : BoardSquare =>
          (Set.Icc a b).indicator (1 : ℝ → ℝ≥0∞)
            ((1 - ε) * ((-1) * p.1.1 + p.1.2) + ((-1) * h.1 + h.2))) =
          ({p : BoardSquare | A ≤ p.1.2 - p.1.1 ∧ p.1.2 - p.1.1 ≤ B}).indicator 1 := by
        ext p
        have hiff : ((1 - ε) * ((-1) * p.1.1 + p.1.2) + ((-1) * h.1 + h.2) ∈ Set.Icc a b) ↔
            (A ≤ p.1.2 - p.1.1 ∧ p.1.2 - p.1.1 ≤ B) := by
          simp only [Set.mem_Icc, A, B, div_le_iff₀ h1e, le_div_iff₀ h1e]
          constructor <;> intro hp <;> constructor <;> linarith
        by_cases hp : (1 - ε) * ((-1) * p.1.1 + p.1.2) + ((-1) * h.1 + h.2) ∈ Set.Icc a b
        · have hp' : p ∈ {q : BoardSquare | A ≤ q.1.2 - q.1.1 ∧ q.1.2 - q.1.1 ≤ B} :=
            hiff.mp hp
          rw [indicator_of_mem hp, indicator_of_mem hp']; rfl
        · have hp' : p ∉ {q : BoardSquare | A ≤ q.1.2 - q.1.1 ∧ q.1.2 - q.1.1 ≤ B} :=
            fun h' => hp (hiff.mpr h')
          rw [indicator_of_notMem hp, indicator_of_notMem hp']
      have hmS : MeasurableSet {p : BoardSquare | A ≤ p.1.2 - p.1.1 ∧ p.1.2 - p.1.1 ≤ B} :=
        ((isClosed_le continuous_const
          ((continuous_snd.comp continuous_subtype_val).sub
            (continuous_fst.comp continuous_subtype_val))).inter
         (isClosed_le
          ((continuous_snd.comp continuous_subtype_val).sub
            (continuous_fst.comp continuous_subtype_val)) continuous_const)).measurableSet
      rw [hset, lintegral_indicator_one hmS, ← hBA_len]
      exact (subUniformPermutons_diag_clamped hdiag hAB).1
  calc
    ENNReal.ofReal (((1 - ε) ^ 2) / (ε ^ 2)) *
        (∫⁻ h in Hbox,
          ∫⁻ p : BoardSquare,
            (Set.Icc a b).indicator (1 : ℝ → ℝ≥0∞)
              ((1 - ε) * (s * p.1.1 + p.1.2) + (s * h.1 + h.2))
            ∂(μ : Measure BoardSquare) ∂volume)
        ≤ ENNReal.ofReal (((1 - ε) ^ 2) / (ε ^ 2)) *
            (∫⁻ _ in Hbox, ENNReal.ofReal ((b - a) / (1 - ε)) ∂volume) :=
          mul_le_mul' le_rfl (lintegral_mono hdiag_h)
    _ = ENNReal.ofReal (((1 - ε) ^ 2) / (ε ^ 2)) *
          (ENNReal.ofReal ((b - a) / (1 - ε)) * ENNReal.ofReal (ε ^ 2)) := by
          rw [lintegral_const, Measure.restrict_apply_univ, hHbox_vol]
    _ = ENNReal.ofReal ((1 - ε) * (b - a)) := by
          rw [← ENNReal.ofReal_mul (div_nonneg hba h1e.le),
            ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          field_simp [hε0.ne', h1e.ne']

lemma gDensity_diag_strip_le {μ : ProbabilityMeasure BoardSquare}
    (hdiag : HasSubUniformDiagonals μ)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 100)
    (s : ℝ) (hs : s = 1 ∨ s = -1) {a b : ℝ} (hab : a ≤ b) :
    ∫⁻ p : BoardSquare,
        ({q : BoardSquare | a ≤ s * q.1.1 + q.1.2 ∧ s * q.1.1 + q.1.2 ≤ b}).indicator
          (fun q => (gDensity μ ε q.1 : ℝ≥0∞)) p ∂boardLebesgue ≤
      ENNReal.ofReal ((1 + ε) * (b - a)) := by
  have h1e : 0 < 1 - ε := by linarith
  have hba : 0 ≤ b - a := sub_nonneg.mpr hab
  have hrew : (fun p : BoardSquare =>
      ({q : BoardSquare | a ≤ s * q.1.1 + q.1.2 ∧ s * q.1.1 + q.1.2 ≤ b}).indicator
        (fun q => (gDensity μ ε q.1 : ℝ≥0∞)) p) =
      fun p => (gDensity μ ε p.1 : ℝ≥0∞) *
        (Set.Icc a b).indicator (1 : ℝ → ℝ≥0∞) (s * p.1.1 + p.1.2) := by
    ext p
    by_cases hp : s * p.1.1 + p.1.2 ∈ Set.Icc a b
    · have hp' : p ∈ {q : BoardSquare | a ≤ s * q.1.1 + q.1.2 ∧ s * q.1.1 + q.1.2 ≤ b} := hp
      rw [indicator_of_mem hp', indicator_of_mem hp]; simp
    · have hp' : p ∉ {q : BoardSquare | a ≤ s * q.1.1 + q.1.2 ∧ s * q.1.1 + q.1.2 ≤ b} := hp
      rw [indicator_of_notMem hp', indicator_of_notMem hp, mul_zero]
  rw [hrew, ← MeasurableEmbedding.lintegral_map measurableEmbedding_boardSquare_coe
    (fun z : ℝ × ℝ =>
      (gDensity μ ε z : ℝ≥0∞) * (Set.Icc a b).indicator (1 : ℝ → ℝ≥0∞) (s * z.1 + z.2)),
    map_boardLebesgue_coe, Measure.prod_restrict]
  change (∫⁻ z in BoardSquare,
      (gDensity μ ε z : ℝ≥0∞) *
        (Set.Icc a b).indicator (1 : ℝ → ℝ≥0∞) (s * z.1 + z.2) ∂volume) ≤ _
  have hsplit : ∀ z ∈ BoardSquare,
      (gDensity μ ε z : ℝ≥0∞) *
        (Set.Icc a b).indicator (1 : ℝ → ℝ≥0∞) (s * z.1 + z.2) =
      ENNReal.ofReal (corrVal ε z) *
        (Set.Icc a b).indicator (1 : ℝ → ℝ≥0∞) (s * z.1 + z.2) +
      ENNReal.ofReal (phiVal μ ε z) *
        (Set.Icc a b).indicator (1 : ℝ → ℝ≥0∞) (s * z.1 + z.2) := by
    intro z hz
    rw [ennreal_gDensity μ hε0 hε1 z]
    have hg : gVal μ ε z = corrVal ε z + phiVal μ ε z := by
      dsimp [gVal, corrVal]; split_ifs; rfl
    rw [hg, ENNReal.ofReal_add (corrVal_nonneg hε0 hε1 z) (phiVal_nonneg μ hε0 z), add_mul]
  have hm_corr : Measurable (fun z : ℝ × ℝ =>
      ENNReal.ofReal (corrVal ε z) *
        (Set.Icc a b).indicator (1 : ℝ → ℝ≥0∞) (s * z.1 + z.2)) := by
    have heq : corrVal ε = BoardSquare.indicator (fun z => 1 - psi ε z.1 * psi ε z.2) := by
      ext z; dsimp [corrVal, Set.indicator]; split_ifs <;> rfl
    rw [heq]
    refine (ENNReal.measurable_ofReal.comp
      (Measurable.indicator ?_ measurableSet_boardSquare)).mul ?_
    · have h1 : Continuous (fun z : ℝ × ℝ => psi ε z.1) := (continuous_psi ε).comp continuous_fst
      have h2 : Continuous (fun z : ℝ × ℝ => psi ε z.2) := (continuous_psi ε).comp continuous_snd
      exact (continuous_const.sub (h1.mul h2)).measurable
    · exact (measurable_one.indicator measurableSet_Icc).comp
        ((measurable_const.mul measurable_fst).add measurable_snd)
  rw [setLIntegral_congr_fun measurableSet_boardSquare (fun z hz => hsplit z hz),
    lintegral_add_left hm_corr]
  calc
    _ ≤ ENNReal.ofReal (2 * ε * (b - a)) + ENNReal.ofReal ((1 - ε) * (b - a)) :=
        add_le_add (corrVal_diag_strip_le hε0 hε1 s hs hab)
          (phiVal_diag_strip_le hdiag hε0 hε1 s hs hab)
    _ = ENNReal.ofReal ((1 + ε) * (b - a)) := by
        rw [← ENNReal.ofReal_add (by positivity) (mul_nonneg h1e.le hba)]
        congr 1; ring

lemma corrVal_total_mass_le {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 100) :
    ∫⁻ p : BoardSquare, ENNReal.ofReal (corrVal ε p.1) ∂boardLebesgue ≤
      ENNReal.ofReal (4 * ε) := by
  have hrew : (fun p : BoardSquare => ENNReal.ofReal (corrVal ε p.1)) =
      fun p => ENNReal.ofReal (corrVal ε p.1) *
        (Set.Icc (-1 : ℝ) 1).indicator (1 : ℝ → ℝ≥0∞) (1 * p.1.1 + p.1.2) := by
    ext p
    have hp : 1 * p.1.1 + p.1.2 ∈ Set.Icc (-1 : ℝ) 1 := by
      rcases p.2 with ⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩⟩
      constructor <;> linarith
    rw [indicator_of_mem hp, Pi.one_apply, mul_one]
  rw [hrew, ← MeasurableEmbedding.lintegral_map measurableEmbedding_boardSquare_coe
    (fun z : ℝ × ℝ =>
      ENNReal.ofReal (corrVal ε z) *
        (Set.Icc (-1 : ℝ) 1).indicator (1 : ℝ → ℝ≥0∞) (1 * z.1 + z.2)),
    map_boardLebesgue_coe, Measure.prod_restrict]
  have hb := corrVal_diag_strip_le hε0 hε1 1 (Or.inl rfl) (a := -1) (b := 1) (by norm_num)
  convert hb using 2
  ring

lemma box_mass_boardLebesgue {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 100) (q : BoardSquare) :
    ∫⁻ p : BoardSquare,
        (boxSet ε p.1.1 p.1.2).indicator (1 : BoardSquare → ℝ≥0∞) q ∂boardLebesgue =
      ENNReal.ofReal (ε ^ 2) := by
  let I1 : Set ℝ := Set.Icc ((1 - ε) * q.1.1 - ε / 2) ((1 - ε) * q.1.1 + ε / 2)
  let I2 : Set ℝ := Set.Icc ((1 - ε) * q.1.2 - ε / 2) ((1 - ε) * q.1.2 + ε / 2)
  have hrew : (fun p : BoardSquare =>
      (boxSet ε p.1.1 p.1.2).indicator (1 : BoardSquare → ℝ≥0∞) q) =
      fun p => (I1.indicator (1 : ℝ → ℝ≥0∞) p.1.1) * (I2.indicator (1 : ℝ → ℝ≥0∞) p.1.2) := by
    ext p
    by_cases h1 : p.1.1 ∈ I1 <;> by_cases h2 : p.1.2 ∈ I2
    · have hq : q ∈ boxSet ε p.1.1 p.1.2 := ⟨h1, h2⟩
      rw [indicator_of_mem hq, indicator_of_mem h1, indicator_of_mem h2]; simp
    · have hq : q ∉ boxSet ε p.1.1 p.1.2 := fun h => h2 h.2
      rw [indicator_of_notMem hq, indicator_of_notMem h2, mul_zero]
    · have hq : q ∉ boxSet ε p.1.1 p.1.2 := fun h => h1 h.1
      rw [indicator_of_notMem hq, indicator_of_notMem h1, zero_mul]
    · have hq : q ∉ boxSet ε p.1.1 p.1.2 := fun h => h1 h.1
      rw [indicator_of_notMem hq, indicator_of_notMem h1, zero_mul]
  rw [hrew, lintegral_boardLebesgue
    (H := fun z : ℝ × ℝ => I1.indicator (1 : ℝ → ℝ≥0∞) z.1 * I2.indicator (1 : ℝ → ℝ≥0∞) z.2)
    (((measurable_one.indicator measurableSet_Icc).comp measurable_fst).mul
      ((measurable_one.indicator measurableSet_Icc).comp measurable_snd))]
  have hin : ∀ x : ℝ,
      (∫⁻ y in BoardInterval,
        I1.indicator (1 : ℝ → ℝ≥0∞) x * I2.indicator (1 : ℝ → ℝ≥0∞) y ∂volume) =
      I1.indicator (1 : ℝ → ℝ≥0∞) x * ENNReal.ofReal ε := by
    intro x
    rw [lintegral_const_mul _ (measurable_one.indicator measurableSet_Icc),
      lintegral_indicator measurableSet_Icc, Measure.restrict_restrict measurableSet_Icc,
      inter_eq_self_of_subset_left (box_interval_subset_boardInterval hε0 hε1 q.2.2),
      ← lintegral_indicator measurableSet_Icc, lintegral_indicator_one measurableSet_Icc,
      Real.volume_Icc]
    congr 1; congr 1; ring
  simp_rw [hin]
  rw [lintegral_mul_const _ (measurable_one.indicator measurableSet_Icc),
    lintegral_indicator measurableSet_Icc, Measure.restrict_restrict measurableSet_Icc,
    inter_eq_self_of_subset_left (box_interval_subset_boardInterval hε0 hε1 q.2.1),
    ← lintegral_indicator measurableSet_Icc, lintegral_indicator_one measurableSet_Icc,
    Real.volume_Icc, ← ENNReal.ofReal_mul (by linarith)]
  congr 1; ring

lemma phiVal_test_bounds (μ : ProbabilityMeasure BoardSquare)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 100)
    (f : BoundedContinuousFunction BoardSquare ℝ≥0)
    (M : ℝ≥0) (hM : ∀ q : BoardSquare, f q ≤ M)
    (δ : ℝ)
    (hosc : ∀ p q : BoardSquare, dist p q ≤ ε →
      ((f p : ℝ≥0∞) ≤ (f q : ℝ≥0∞) + ENNReal.ofReal δ ∧
       (f q : ℝ≥0∞) ≤ (f p : ℝ≥0∞) + ENNReal.ofReal δ)) :
    (∫⁻ p : BoardSquare,
        (f p : ℝ≥0∞) * ENNReal.ofReal (phiVal μ ε p.1) ∂boardLebesgue) ≤
      (∫⁻ q : BoardSquare, (f q : ℝ≥0∞) ∂(μ : Measure BoardSquare)) + ENNReal.ofReal δ ∧
    (∫⁻ q : BoardSquare, (f q : ℝ≥0∞) ∂(μ : Measure BoardSquare)) ≤
      (∫⁻ p : BoardSquare,
        (f p : ℝ≥0∞) * ENNReal.ofReal (phiVal μ ε p.1) ∂boardLebesgue) +
      ENNReal.ofReal δ + ENNReal.ofReal (2 * ε) * (M : ℝ≥0∞) := by
  have hexp : ∀ p : BoardSquare,
      (f p : ℝ≥0∞) * ENNReal.ofReal (phiVal μ ε p.1) =
      ENNReal.ofReal (((1 - ε) ^ 2) / (ε ^ 2)) *
        ∫⁻ q : BoardSquare,
          (f p : ℝ≥0∞) * (boxSet ε p.1.1 p.1.2).indicator (1 : BoardSquare → ℝ≥0∞) q
        ∂(μ : Measure BoardSquare) := by
    intro p
    rw [ennreal_phiVal μ hε0 p.1, ← mul_assoc, mul_comm (f p : ℝ≥0∞), mul_assoc,
      lintegral_const_mul _ (measurable_one.indicator (measurableSet_boxSet ε p.1.1 p.1.2)),
      lintegral_indicator_one (measurableSet_boxSet ε p.1.1 p.1.2)]
  have hm_pq : Measurable (Function.uncurry fun (p q : BoardSquare) =>
      (f p : ℝ≥0∞) * (boxSet ε p.1.1 p.1.2).indicator (1 : BoardSquare → ℝ≥0∞) q) := by
    have hf_m : Measurable (fun pq : BoardSquare × BoardSquare => (f pq.1 : ℝ≥0∞)) :=
      (ENNReal.continuous_coe.comp (f.continuous.comp continuous_fst)).measurable
    have hb_m : Measurable (fun pq : BoardSquare × BoardSquare =>
        (boxSet ε pq.1.1.1 pq.1.1.2).indicator (1 : BoardSquare → ℝ≥0∞) pq.2) :=
      (measurable_boxIndicator_uncurry ε).comp
        ((measurable_subtype_coe.comp measurable_fst).prodMk measurable_snd)
    exact hf_m.mul hb_m
  have hJ_eq :
      (∫⁻ p : BoardSquare,
        (f p : ℝ≥0∞) * ENNReal.ofReal (phiVal μ ε p.1) ∂boardLebesgue) =
      ENNReal.ofReal (((1 - ε) ^ 2) / (ε ^ 2)) *
        ∫⁻ q : BoardSquare,
          (∫⁻ p : BoardSquare,
            (f p : ℝ≥0∞) * (boxSet ε p.1.1 p.1.2).indicator (1 : BoardSquare → ℝ≥0∞) q
            ∂boardLebesgue) ∂(μ : Measure BoardSquare) := by
    simp_rw [hexp]
    have hfin : boardLebesgue univ < ⊤ := by
      have h1 : boardLebesgue univ =
          ∫⁻ p : BoardSquare, (fun _ : ℝ × ℝ => (1 : ℝ≥0∞)) p.1 ∂boardLebesgue := by simp
      rw [h1, lintegral_boardLebesgue (H := fun _ => (1 : ℝ≥0∞)) measurable_const,
        lintegral_const, Measure.restrict_apply_univ, volume_boardInterval, mul_one,
        lintegral_const, Measure.restrict_apply_univ, volume_boardInterval, mul_one]
      exact ENNReal.one_lt_top
    have : IsFiniteMeasure boardLebesgue := ⟨hfin⟩
    have hm_int : Measurable (fun p : BoardSquare =>
        ∫⁻ q : BoardSquare,
          (f p : ℝ≥0∞) * (boxSet ε p.1.1 p.1.2).indicator (1 : BoardSquare → ℝ≥0∞) q
        ∂(μ : Measure BoardSquare)) :=
      Measurable.lintegral_prod_right' hm_pq
    rw [lintegral_const_mul _ hm_int, lintegral_lintegral_swap hm_pq.aemeasurable]
  have hdist_box : ∀ p q : BoardSquare, q ∈ boxSet ε p.1.1 p.1.2 → dist p q ≤ ε := by
    intro p q hq
    rcases hq with ⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩⟩
    rcases q.2 with ⟨⟨hqx1, hqx2⟩, ⟨hqy1, hqy2⟩⟩
    change max |p.1.1 - q.1.1| |p.1.2 - q.1.2| ≤ ε
    rw [max_le_iff, abs_le, abs_le]
    refine ⟨⟨by nlinarith, by nlinarith⟩, ⟨by nlinarith, by nlinarith⟩⟩
  have hq_up : ∀ q : BoardSquare,
      (∫⁻ p : BoardSquare,
        (f p : ℝ≥0∞) * (boxSet ε p.1.1 p.1.2).indicator (1 : BoardSquare → ℝ≥0∞) q
        ∂boardLebesgue) ≤
      ((f q : ℝ≥0∞) + ENNReal.ofReal δ) * ENNReal.ofReal (ε ^ 2) := by
    intro q
    calc
      _ ≤ ∫⁻ p : BoardSquare,
            ((f q : ℝ≥0∞) + ENNReal.ofReal δ) *
              (boxSet ε p.1.1 p.1.2).indicator (1 : BoardSquare → ℝ≥0∞) q ∂boardLebesgue := by
          refine lintegral_mono fun p => ?_
          by_cases hq : q ∈ boxSet ε p.1.1 p.1.2
          · rw [indicator_of_mem hq, Pi.one_apply, mul_one, mul_one]
            exact (hosc p q (hdist_box p q hq)).1
          · rw [indicator_of_notMem hq, mul_zero, mul_zero]
      _ = ((f q : ℝ≥0∞) + ENNReal.ofReal δ) * ENNReal.ofReal (ε ^ 2) := by
          have hm_q : Measurable (fun p : BoardSquare =>
              (boxSet ε p.1.1 p.1.2).indicator (1 : BoardSquare → ℝ≥0∞) q) :=
            (measurable_boxIndicator_uncurry ε).comp
              (measurable_subtype_coe.prodMk measurable_const)
          rw [lintegral_const_mul _ hm_q, box_mass_boardLebesgue hε0 hε1 q]
  have hq_lo : ∀ q : BoardSquare,
      (f q : ℝ≥0∞) * ENNReal.ofReal (ε ^ 2) ≤
      (∫⁻ p : BoardSquare,
        (f p : ℝ≥0∞) * (boxSet ε p.1.1 p.1.2).indicator (1 : BoardSquare → ℝ≥0∞) q
        ∂boardLebesgue) +
      ENNReal.ofReal δ * ENNReal.ofReal (ε ^ 2) := by
    intro q
    have hm_q : Measurable (fun p : BoardSquare =>
        (boxSet ε p.1.1 p.1.2).indicator (1 : BoardSquare → ℝ≥0∞) q) :=
      (measurable_boxIndicator_uncurry ε).comp
        (measurable_subtype_coe.prodMk measurable_const)
    have hm_fp : Measurable (fun p : BoardSquare =>
        (f p : ℝ≥0∞) * (boxSet ε p.1.1 p.1.2).indicator (1 : BoardSquare → ℝ≥0∞) q) :=
      ((ENNReal.continuous_coe.comp f.continuous).measurable).mul hm_q
    calc
      (f q : ℝ≥0∞) * ENNReal.ofReal (ε ^ 2)
          = ∫⁻ p : BoardSquare,
              (f q : ℝ≥0∞) * (boxSet ε p.1.1 p.1.2).indicator (1 : BoardSquare → ℝ≥0∞) q
              ∂boardLebesgue := by
            rw [lintegral_const_mul _ hm_q, box_mass_boardLebesgue hε0 hε1 q]
      _ ≤ ∫⁻ p : BoardSquare,
            ((f p : ℝ≥0∞) * (boxSet ε p.1.1 p.1.2).indicator (1 : BoardSquare → ℝ≥0∞) q +
             ENNReal.ofReal δ * (boxSet ε p.1.1 p.1.2).indicator (1 : BoardSquare → ℝ≥0∞) q)
            ∂boardLebesgue := by
            refine lintegral_mono fun p => ?_
            by_cases hq : q ∈ boxSet ε p.1.1 p.1.2
            · rw [indicator_of_mem hq, Pi.one_apply, mul_one, mul_one, mul_one]
              exact (hosc p q (hdist_box p q hq)).2
            · rw [indicator_of_notMem hq]; simp
      _ = _ := by
            rw [lintegral_add_left hm_fp, lintegral_const_mul _ hm_q,
              box_mass_boardLebesgue hε0 hε1 q]
  have hf_meas : Measurable (fun q : BoardSquare => (f q : ℝ≥0∞)) :=
    (ENNReal.continuous_coe.comp f.continuous).measurable
  have hm_add : Measurable (fun q : BoardSquare => (f q : ℝ≥0∞) + ENNReal.ofReal δ) :=
    hf_meas.add measurable_const
  have h1e_sq_le : ENNReal.ofReal ((1 - ε) ^ 2) ≤ 1 := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (by nlinarith)
  have hcancel : ENNReal.ofReal (((1 - ε) ^ 2) / (ε ^ 2)) * ENNReal.ofReal (ε ^ 2) =
      ENNReal.ofReal ((1 - ε) ^ 2) := by
    rw [← ENNReal.ofReal_mul (by positivity), div_mul_cancel₀ _ (by positivity)]
  constructor
  · rw [hJ_eq]
    calc
      ENNReal.ofReal (((1 - ε) ^ 2) / (ε ^ 2)) *
          (∫⁻ q : BoardSquare,
            (∫⁻ p : BoardSquare,
              (f p : ℝ≥0∞) * (boxSet ε p.1.1 p.1.2).indicator (1 : BoardSquare → ℝ≥0∞) q
              ∂boardLebesgue) ∂(μ : Measure BoardSquare))
          ≤ ENNReal.ofReal (((1 - ε) ^ 2) / (ε ^ 2)) *
              (∫⁻ q : BoardSquare,
                ((f q : ℝ≥0∞) + ENNReal.ofReal δ) * ENNReal.ofReal (ε ^ 2)
                ∂(μ : Measure BoardSquare)) :=
            mul_le_mul' le_rfl (lintegral_mono hq_up)
      _ = ENNReal.ofReal ((1 - ε) ^ 2) *
            ((∫⁻ q : BoardSquare, (f q : ℝ≥0∞) ∂(μ : Measure BoardSquare)) +
              ENNReal.ofReal δ) := by
            rw [lintegral_mul_const _ hm_add,
              lintegral_add_left hf_meas, lintegral_const, measure_univ, mul_one,
              ← mul_assoc, mul_comm (ENNReal.ofReal (((1 - ε) ^ 2) / (ε ^ 2))),
              mul_assoc, hcancel, mul_comm]
      _ ≤ 1 *
            ((∫⁻ q : BoardSquare, (f q : ℝ≥0∞) ∂(μ : Measure BoardSquare)) +
              ENNReal.ofReal δ) :=
            mul_le_mul' h1e_sq_le le_rfl
      _ = (∫⁻ q : BoardSquare, (f q : ℝ≥0∞) ∂(μ : Measure BoardSquare)) + ENNReal.ofReal δ :=
            one_mul _
  · have hI_le_M :
        (∫⁻ q : BoardSquare, (f q : ℝ≥0∞) ∂(μ : Measure BoardSquare)) ≤ (M : ℝ≥0∞) := by
      calc
        (∫⁻ q : BoardSquare, (f q : ℝ≥0∞) ∂(μ : Measure BoardSquare))
            ≤ ∫⁻ _ : BoardSquare, (M : ℝ≥0∞) ∂(μ : Measure BoardSquare) := by
              refine lintegral_mono fun q => ?_
              exact ENNReal.coe_le_coe.mpr (hM q)
        _ = (M : ℝ≥0∞) := by rw [lintegral_const, measure_univ, mul_one]
    have hlo_int :
        ENNReal.ofReal ((1 - ε) ^ 2) *
          (∫⁻ q : BoardSquare, (f q : ℝ≥0∞) ∂(μ : Measure BoardSquare)) ≤
        (∫⁻ p : BoardSquare,
          (f p : ℝ≥0∞) * ENNReal.ofReal (phiVal μ ε p.1) ∂boardLebesgue) +
        ENNReal.ofReal δ := by
      have hint := lintegral_mono (μ := (μ : Measure BoardSquare)) hq_lo
      rw [lintegral_mul_const _ hf_meas,
        lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one] at hint
      have hmul := mul_le_mul' (le_refl (ENNReal.ofReal (((1 - ε) ^ 2) / (ε ^ 2)))) hint
      rw [mul_add, ← hJ_eq] at hmul
      have hlhs : ENNReal.ofReal (((1 - ε) ^ 2) / (ε ^ 2)) *
          ((∫⁻ q : BoardSquare, (f q : ℝ≥0∞) ∂(μ : Measure BoardSquare)) *
            ENNReal.ofReal (ε ^ 2)) =
          ENNReal.ofReal ((1 - ε) ^ 2) *
            (∫⁻ q : BoardSquare, (f q : ℝ≥0∞) ∂(μ : Measure BoardSquare)) := by
        rw [← mul_assoc, mul_comm (ENNReal.ofReal (((1 - ε) ^ 2) / (ε ^ 2))),
          mul_assoc, hcancel, mul_comm]
      have hrhs_d : ENNReal.ofReal (((1 - ε) ^ 2) / (ε ^ 2)) *
          (ENNReal.ofReal δ * ENNReal.ofReal (ε ^ 2)) ≤ ENNReal.ofReal δ := by
        have heq_d : ENNReal.ofReal (((1 - ε) ^ 2) / (ε ^ 2)) *
            (ENNReal.ofReal δ * ENNReal.ofReal (ε ^ 2)) =
            ENNReal.ofReal ((1 - ε) ^ 2) * ENNReal.ofReal δ := by
          rw [← mul_assoc, mul_comm (ENNReal.ofReal (((1 - ε) ^ 2) / (ε ^ 2))),
            mul_assoc, hcancel, mul_comm]
        rw [heq_d]
        calc
          ENNReal.ofReal ((1 - ε) ^ 2) * ENNReal.ofReal δ
              ≤ 1 * ENNReal.ofReal δ := mul_le_mul' h1e_sq_le le_rfl
          _ = ENNReal.ofReal δ := one_mul _
      rw [hlhs] at hmul
      exact hmul.trans (add_le_add le_rfl hrhs_d)
    have h1_le : (1 : ℝ≥0∞) ≤ ENNReal.ofReal ((1 - ε) ^ 2) + ENNReal.ofReal (2 * ε) := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (by nlinarith)
    calc
      (∫⁻ q : BoardSquare, (f q : ℝ≥0∞) ∂(μ : Measure BoardSquare))
          = 1 * (∫⁻ q : BoardSquare, (f q : ℝ≥0∞) ∂(μ : Measure BoardSquare)) := (one_mul _).symm
      _ ≤ (ENNReal.ofReal ((1 - ε) ^ 2) + ENNReal.ofReal (2 * ε)) *
            (∫⁻ q : BoardSquare, (f q : ℝ≥0∞) ∂(μ : Measure BoardSquare)) :=
          mul_le_mul' h1_le le_rfl
      _ = ENNReal.ofReal ((1 - ε) ^ 2) *
            (∫⁻ q : BoardSquare, (f q : ℝ≥0∞) ∂(μ : Measure BoardSquare)) +
          ENNReal.ofReal (2 * ε) *
            (∫⁻ q : BoardSquare, (f q : ℝ≥0∞) ∂(μ : Measure BoardSquare)) := add_mul _ _ _
      _ ≤ ((∫⁻ p : BoardSquare,
              (f p : ℝ≥0∞) * ENNReal.ofReal (phiVal μ ε p.1) ∂boardLebesgue) +
            ENNReal.ofReal δ) +
          ENNReal.ofReal (2 * ε) * (M : ℝ≥0∞) :=
          add_le_add hlo_int (mul_le_mul' le_rfl hI_le_M)

end SimkinQueenonClosureImpl.Results.SimkinQueenonClosure
