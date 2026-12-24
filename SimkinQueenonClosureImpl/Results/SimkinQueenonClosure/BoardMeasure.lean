module

public import SimkinQueenonClosureImpl.Results.SimkinQueenonClosure.Statement
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Portmanteau

/-!
# Weak Closedness of `SubUniformPermutons`, `boardLebesgue` Fubini Bridge, and Simkin's `3`-Step Slack Queenon

This module establishes:
1. `queenons_subset_subUniformPermutons`: the forward inclusion `Queenons ⊆ SubUniformPermutons`
   (`Γ ⊆ Γ'`), via the Portmanteau theorem on closed strips and open `δ`-thickenings.
2. Iterated-integral (`lintegral`) formulas for `boardLebesgue` on `[-1/2, 1/2]²`.
3. Simkin's `3`-step slack density `kappaDensity` (Observation 3.8), its exact row/column unit
   marginals, constancy on refined `3m × 3m` cells, and its `4/5` diagonal strip bound.
-/

@[expose] public section

namespace SimkinQueenonClosureImpl.Results.SimkinQueenonClosure

open MeasureTheory Set Filter
open scoped Topology ENNReal NNReal

/-! ## Section 1: Weak closedness of `SubUniformPermutons` (`Queenons ⊆ SubUniformPermutons`) -/

lemma subUniformPermutons_diag_clamped {μ : ProbabilityMeasure BoardSquare}
    (hdiag : HasSubUniformDiagonals μ) {a b : ℝ} (hab : a ≤ b) :
    (μ : Measure BoardSquare)
        {p : BoardSquare | a ≤ p.1.2 - p.1.1 ∧ p.1.2 - p.1.1 ≤ b} ≤
      ENNReal.ofReal (b - a) ∧
    (μ : Measure BoardSquare)
        {p : BoardSquare | a ≤ p.1.1 + p.1.2 ∧ p.1.1 + p.1.2 ≤ b} ≤
      ENNReal.ofReal (b - a) := by
  have hpoint_minus : ∀ p : BoardSquare, -1 ≤ p.1.2 - p.1.1 ∧ p.1.2 - p.1.1 ≤ 1 := by
    intro p
    rcases p.2 with ⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩⟩
    constructor <;> linarith
  have hpoint_plus : ∀ p : BoardSquare, -1 ≤ p.1.1 + p.1.2 ∧ p.1.1 + p.1.2 ≤ 1 := by
    intro p
    rcases p.2 with ⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩⟩
    constructor <;> linarith
  by_cases hempty : b < -1 ∨ 1 < a
  · refine ⟨?_, ?_⟩
    · have hsub : {p : BoardSquare | a ≤ p.1.2 - p.1.1 ∧ p.1.2 - p.1.1 ≤ b} = ∅ := by
        ext p; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
        intro h1 h2
        have hp := hpoint_minus p
        rcases hempty with hb | ha <;> linarith
      rw [hsub]; simp
    · have hsub : {p : BoardSquare | a ≤ p.1.1 + p.1.2 ∧ p.1.1 + p.1.2 ≤ b} = ∅ := by
        ext p; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
        intro h1 h2
        have hp := hpoint_plus p
        rcases hempty with hb | ha <;> linarith
      rw [hsub]; simp
  · push Not at hempty
    rcases hempty with ⟨hb_ge, ha_le⟩
    let a' : ℝ := max (-1) a
    let b' : ℝ := min 1 b
    have ha' : -1 ≤ a' := le_max_left _ _
    have hab' : a' ≤ b' := by
      simp only [a', b', max_le_iff, le_min_iff]
      exact ⟨⟨by norm_num, ha_le⟩, ⟨hb_ge, hab⟩⟩
    have hb' : b' ≤ 1 := min_le_left _ _
    have hlen : b' - a' ≤ b - a := by
      have h1 : a ≤ a' := le_max_right _ _
      have h2 : b' ≤ b := min_le_right _ _
      linarith
    have hmain := hdiag a' b' ha' hab' hb'
    refine ⟨?_, ?_⟩
    · have heq : {p : BoardSquare | a ≤ p.1.2 - p.1.1 ∧ p.1.2 - p.1.1 ≤ b} =
          {p : BoardSquare | a' ≤ p.1.2 - p.1.1 ∧ p.1.2 - p.1.1 ≤ b'} := by
        ext p
        have hp := hpoint_minus p
        simp only [mem_ofPred_eq, a', b', max_le_iff, le_min_iff]
        tauto
      rw [heq]
      exact hmain.1.trans (ENNReal.ofReal_le_ofReal hlen)
    · have heq : {p : BoardSquare | a ≤ p.1.1 + p.1.2 ∧ p.1.1 + p.1.2 ≤ b} =
          {p : BoardSquare | a' ≤ p.1.1 + p.1.2 ∧ p.1.1 + p.1.2 ≤ b'} := by
        ext p
        have hp := hpoint_plus p
        simp only [mem_ofPred_eq, a', b', max_le_iff, le_min_iff]
        tauto
      rw [heq]
      exact hmain.2.trans (ENNReal.ofReal_le_ofReal hlen)

lemma isPermuton_coord_clamped {γ : ProbabilityMeasure BoardSquare}
    (hperm : IsPermuton γ) {a b : ℝ} (hab : a ≤ b) :
    (γ : Measure BoardSquare) {p : BoardSquare | a ≤ p.1.1 ∧ p.1.1 ≤ b} ≤
      ENNReal.ofReal (b - a) ∧
    (γ : Measure BoardSquare) {p : BoardSquare | a ≤ p.1.2 ∧ p.1.2 ≤ b} ≤
      ENNReal.ofReal (b - a) := by
  by_cases hempty : b < -(1 / 2) ∨ (1 / 2 : ℝ) < a
  · refine ⟨?_, ?_⟩
    · have hsub : {p : BoardSquare | a ≤ p.1.1 ∧ p.1.1 ≤ b} = ∅ := by
        ext p; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
        intro h1 h2; rcases p.2.1 with ⟨hx1, hx2⟩
        rcases hempty with hb | ha <;> linarith
      rw [hsub]; simp
    · have hsub : {p : BoardSquare | a ≤ p.1.2 ∧ p.1.2 ≤ b} = ∅ := by
        ext p; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
        intro h1 h2; rcases p.2.2 with ⟨hy1, hy2⟩
        rcases hempty with hb | ha <;> linarith
      rw [hsub]; simp
  · push Not at hempty
    rcases hempty with ⟨hb_ge, ha_le⟩
    let a' : ℝ := max (-(1 / 2)) a
    let b' : ℝ := min (1 / 2) b
    have ha' : -(1 / 2) ≤ a' := le_max_left _ _
    have hab' : a' ≤ b' := by
      simp only [a', b', max_le_iff, le_min_iff]
      exact ⟨⟨by norm_num, ha_le⟩, ⟨hb_ge, hab⟩⟩
    have hb' : b' ≤ 1 / 2 := min_le_left _ _
    have hlen : b' - a' ≤ b - a := by
      have h1 : a ≤ a' := le_max_right _ _
      have h2 : b' ≤ b := min_le_right _ _
      linarith
    have hmain := hperm a' b' ha' hab' hb'
    refine ⟨?_, ?_⟩
    · have heq : {p : BoardSquare | a ≤ p.1.1 ∧ p.1.1 ≤ b} =
          {p : BoardSquare | a' ≤ p.1.1 ∧ p.1.1 ≤ b'} := by
        ext p; rcases p.2.1 with ⟨hx1, hx2⟩
        simp only [mem_ofPred_eq, a', b', max_le_iff, le_min_iff]; tauto
      rw [heq, hmain.1]
      exact ENNReal.ofReal_le_ofReal hlen
    · have heq : {p : BoardSquare | a ≤ p.1.2 ∧ p.1.2 ≤ b} =
          {p : BoardSquare | a' ≤ p.1.2 ∧ p.1.2 ≤ b'} := by
        ext p; rcases p.2.2 with ⟨hy1, hy2⟩
        simp only [mem_ofPred_eq, a', b', max_le_iff, le_min_iff]; tauto
      rw [heq, hmain.2]
      exact ENNReal.ofReal_le_ofReal hlen

private lemma linear_strip_upper_closed
    {μ : ProbabilityMeasure BoardSquare}
    {L : Filter (ProbabilityMeasure BoardSquare)} [L.NeBot]
    (hlim : Tendsto id L (𝓝 μ))
    (φ : BoardSquare → ℝ) (hφ : Continuous φ)
    {a b : ℝ} (hab : a ≤ b)
    (hbound : ∀ᶠ (ν : ProbabilityMeasure BoardSquare) in L, ∀ c d : ℝ, c ≤ d →
      (ν : Measure BoardSquare) {p : BoardSquare | c ≤ φ p ∧ φ p ≤ d} ≤ ENNReal.ofReal (d - c)) :
    (μ : Measure BoardSquare) {p : BoardSquare | a ≤ φ p ∧ φ p ≤ b} ≤ ENNReal.ofReal (b - a) := by
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  let δ : ℝ := (ε : ℝ) / 2
  have hδ : 0 < δ := by
    dsimp [δ]
    have : (0 : ℝ) < (ε : ℝ) := by exact_mod_cast hε
    linarith
  let G : Set BoardSquare := {p : BoardSquare | a - δ < φ p ∧ φ p < b + δ}
  have hG_open : IsOpen G :=
    (isOpen_lt continuous_const hφ).inter (isOpen_lt hφ continuous_const)
  have hsub : {p : BoardSquare | a ≤ φ p ∧ φ p ≤ b} ⊆ G := by
    intro p hp; exact ⟨by linarith [hp.1], by linarith [hp.2]⟩
  have hopen := ProbabilityMeasure.le_liminf_measure_open_of_tendsto hlim hG_open
  have hev : (fun ν : ProbabilityMeasure BoardSquare => (ν : Measure BoardSquare) G) ≤ᶠ[L]
      fun _ => ENNReal.ofReal ((b - a) + 2 * δ) := by
    filter_upwards [hbound] with ν hν
    have hG_sub : G ⊆ {p : BoardSquare | a - δ ≤ φ p ∧ φ p ≤ b + δ} := by
      intro p hp; exact ⟨hp.1.le, hp.2.le⟩
    refine (measure_mono hG_sub).trans ?_
    have h1 := hν (a - δ) (b + δ) (by linarith)
    convert h1 using 2
    ring
  have hliminf_le :
      (L.liminf fun ν : ProbabilityMeasure BoardSquare => (ν : Measure BoardSquare) G) ≤
        ENNReal.ofReal ((b - a) + 2 * δ) := by
    refine (liminf_le_liminf hev).trans ?_
    simp
  calc
    (μ : Measure BoardSquare) {p : BoardSquare | a ≤ φ p ∧ φ p ≤ b}
        ≤ (μ : Measure BoardSquare) G := measure_mono hsub
    _ ≤ L.liminf fun ν : ProbabilityMeasure BoardSquare => (ν : Measure BoardSquare) G := hopen
    _ ≤ ENNReal.ofReal ((b - a) + 2 * δ) := hliminf_le
    _ = ENNReal.ofReal (b - a) + (ε : ℝ≥0∞) := by
      have hba : 0 ≤ b - a := sub_nonneg.mpr hab
      have h2δ : 2 * δ = (ε : ℝ) := by dsimp [δ]; ring
      rw [h2δ, ENNReal.ofReal_add hba (NNReal.coe_nonneg ε), ENNReal.ofReal_coe_nnreal]

private lemma linear_strip_lower_closed
    {μ : ProbabilityMeasure BoardSquare}
    {L : Filter (ProbabilityMeasure BoardSquare)} [L.NeBot]
    (hlim : Tendsto id L (𝓝 μ))
    (φ : BoardSquare → ℝ) (hφ : Continuous φ)
    {a b : ℝ}
    (hbound : ∀ᶠ (ν : ProbabilityMeasure BoardSquare) in L,
      ENNReal.ofReal (b - a) ≤ (ν : Measure BoardSquare) {p : BoardSquare | a ≤ φ p ∧ φ p ≤ b}) :
    ENNReal.ofReal (b - a) ≤ (μ : Measure BoardSquare) {p : BoardSquare | a ≤ φ p ∧ φ p ≤ b} := by
  let F : Set BoardSquare := {p : BoardSquare | a ≤ φ p ∧ φ p ≤ b}
  have hF_closed : IsClosed F :=
    (isClosed_le continuous_const hφ).inter (isClosed_le hφ continuous_const)
  have hclosed := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hlim hF_closed
  have hlimsup_ge : ENNReal.ofReal (b - a) ≤
      L.limsup fun ν : ProbabilityMeasure BoardSquare => (ν : Measure BoardSquare) F := by
    calc
      ENNReal.ofReal (b - a)
          = L.limsup fun _ : ProbabilityMeasure BoardSquare => ENNReal.ofReal (b - a) := by simp
      _ ≤ L.limsup fun ν : ProbabilityMeasure BoardSquare => (ν : Measure BoardSquare) F :=
          limsup_le_limsup hbound
  exact hlimsup_ge.trans hclosed

lemma isClosed_subUniformPermutons : IsClosed SubUniformPermutons := by
  rw [← closure_subset_iff_isClosed]
  intro μ hμ
  let L : Filter (ProbabilityMeasure BoardSquare) := 𝓝 μ ⊓ 𝓟 SubUniformPermutons
  have : L.NeBot := mem_closure_iff_clusterPt.mp hμ
  have hlim : Tendsto id L (𝓝 μ) := tendsto_inf_left tendsto_id
  have hmem : SubUniformPermutons ∈ L := mem_inf_of_right (mem_principal_self _)
  have hcx : Continuous (fun p : BoardSquare => p.1.1) :=
    continuous_fst.comp continuous_subtype_val
  have hcy : Continuous (fun p : BoardSquare => p.1.2) :=
    continuous_snd.comp continuous_subtype_val
  refine ⟨?_, ?_⟩
  · intro a b ha hab hb
    refine ⟨le_antisymm ?_ ?_, le_antisymm ?_ ?_⟩
    · refine linear_strip_upper_closed hlim (fun p => p.1.1) hcx hab ?_
      filter_upwards [hmem] with ν hν c d hcd
      exact (isPermuton_coord_clamped hν.1 hcd).1
    · refine linear_strip_lower_closed hlim (fun p => p.1.1) hcx ?_
      filter_upwards [hmem] with ν hν
      exact ((hν.1 a b ha hab hb).1).ge
    · refine linear_strip_upper_closed hlim (fun p => p.1.2) hcy hab ?_
      filter_upwards [hmem] with ν hν c d hcd
      exact (isPermuton_coord_clamped hν.1 hcd).2
    · refine linear_strip_lower_closed hlim (fun p => p.1.2) hcy ?_
      filter_upwards [hmem] with ν hν
      exact ((hν.1 a b ha hab hb).2).ge
  · intro a b _ hab _
    refine ⟨?_, ?_⟩
    · refine linear_strip_upper_closed hlim (fun p => p.1.2 - p.1.1) (hcy.sub hcx) hab ?_
      filter_upwards [hmem] with ν hν c d hcd
      exact (subUniformPermutons_diag_clamped hν.2 hcd).1
    · refine linear_strip_upper_closed hlim (fun p => p.1.1 + p.1.2) (hcx.add hcy) hab ?_
      filter_upwards [hmem] with ν hν c d hcd
      exact (subUniformPermutons_diag_clamped hν.2 hcd).2

theorem queenons_subset_subUniformPermutons : Queenons ⊆ SubUniformPermutons := by
  refine closure_minimal ?_ isClosed_subUniformPermutons
  rintro γ ⟨⟨N, _, hperm, _⟩, hdiag⟩
  exact ⟨hperm, hdiag⟩


/-! ## Section 2: `boardLebesgue` Fubini Bridge and Step Permutons from Row/Column-Stochastic Matrices -/

lemma measurableSet_boardInterval : MeasurableSet BoardInterval :=
  measurableSet_Icc

lemma measurableSet_boardSquare : MeasurableSet BoardSquare :=
  measurableSet_boardInterval.prod measurableSet_boardInterval

lemma measurableEmbedding_boardSquare_coe :
    MeasurableEmbedding (Subtype.val : BoardSquare → ℝ × ℝ) :=
  MeasurableEmbedding.subtype_coe measurableSet_boardSquare

lemma map_boardLebesgue_coe :
    boardLebesgue.map (Subtype.val : BoardSquare → ℝ × ℝ) =
      (volume.restrict BoardInterval).prod (volume.restrict BoardInterval) := by
  dsimp [boardLebesgue]
  rw [MeasurableEmbedding.map_comap measurableEmbedding_boardSquare_coe,
    Subtype.range_coe_subtype, ofPred_mem_eq, Measure.prod_restrict]
  rfl

lemma lintegral_boardLebesgue {H : ℝ × ℝ → ℝ≥0∞} (hH : Measurable H) :
    ∫⁻ p : BoardSquare, H p.1 ∂boardLebesgue =
      ∫⁻ x in BoardInterval, ∫⁻ y in BoardInterval, H (x, y) ∂volume ∂volume := by
  rw [← MeasurableEmbedding.lintegral_map measurableEmbedding_boardSquare_coe H,
    map_boardLebesgue_coe, lintegral_prod H hH.aemeasurable]

lemma lintegral_boardLebesgue_swap {H : ℝ × ℝ → ℝ≥0∞} (hH : Measurable H) :
    ∫⁻ p : BoardSquare, H p.1 ∂boardLebesgue =
      ∫⁻ y in BoardInterval, ∫⁻ x in BoardInterval, H (x, y) ∂volume ∂volume := by
  rw [lintegral_boardLebesgue hH]
  exact lintegral_lintegral_swap (by fun_prop)

lemma volume_boardInterval : volume BoardInterval = 1 := by
  dsimp [BoardInterval]
  rw [Real.volume_Icc]
  norm_num

/-- Open `1`-dimensional grid interval `((i : ℝ)/N - 1/2, (i + 1 : ℝ)/N - 1/2)`. -/
def cellInterval (N : ℕ) (i : Fin N) : Set ℝ :=
  Set.Ioo ((i : ℝ) / (N : ℝ) - 1 / 2) (((i : ℝ) + 1) / (N : ℝ) - 1 / 2)

lemma measurableSet_cellInterval (N : ℕ) (i : Fin N) : MeasurableSet (cellInterval N i) :=
  measurableSet_Ioo

lemma measurableSet_gridCell (N : ℕ) (i j : Fin N) : MeasurableSet (gridCell N i j) := by
  have heq : gridCell N i j =
      (Subtype.val : BoardSquare → ℝ × ℝ) ⁻¹' (cellInterval N i ×ˢ cellInterval N j) := by
    ext p; rfl
  rw [heq]
  exact measurable_subtype_coe
    ((measurableSet_cellInterval N i).prod (measurableSet_cellInterval N j))

lemma cellInterval_subset_boardInterval {N : ℕ} (hN : 0 < N) (i : Fin N) :
    cellInterval N i ⊆ BoardInterval := by
  intro x hx
  rcases hx with ⟨hx1, hx2⟩
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hi0 : (0 : ℝ) ≤ (i : ℝ) / (N : ℝ) := div_nonneg (Nat.cast_nonneg i) hN_pos.le
  have hi1 : ((i : ℝ) + 1) / (N : ℝ) ≤ 1 := by
    rw [div_le_one hN_pos]
    exact_mod_cast Nat.succ_le_of_lt i.2
  exact ⟨by linarith, by linarith⟩

lemma disjoint_cellInterval {N : ℕ} (hN : 0 < N) {i j : Fin N} (hij : i ≠ j) :
    Disjoint (cellInterval N i) (cellInterval N j) := by
  rw [Set.disjoint_left]
  intro x hxi hxj
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
  · have hle : ((i : ℝ) + 1) / (N : ℝ) ≤ (j : ℝ) / (N : ℝ) := by
      rw [div_le_div_iff_of_pos_right hN_pos]
      exact_mod_cast Nat.succ_le_of_lt hlt
    linarith [hxi.2, hxj.1]
  · have hle : ((j : ℝ) + 1) / (N : ℝ) ≤ (i : ℝ) / (N : ℝ) := by
      rw [div_le_div_iff_of_pos_right hN_pos]
      exact_mod_cast Nat.succ_le_of_lt hgt
    linarith [hxj.2, hxi.1]

lemma volume_cellInterval {N : ℕ} (hN : 0 < N) (i : Fin N) :
    volume (cellInterval N i) = ENNReal.ofReal (1 / (N : ℝ)) := by
  dsimp [cellInterval]
  rw [Real.volume_Ioo]
  congr 1
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  field_simp [hN_ne]
  ring

lemma volume_boardInterval_diff_cellIntervals {N : ℕ} (hN : 0 < N) :
    volume (BoardInterval \ ⋃ i : Fin N, cellInterval N i) = 0 := by
  let U : Set ℝ := ⋃ i : Fin N, cellInterval N i
  have hU_meas : MeasurableSet U := MeasurableSet.iUnion (measurableSet_cellInterval N)
  have hU_sub : U ⊆ BoardInterval := iUnion_subset (cellInterval_subset_boardInterval hN)
  have hU_vol : volume U = 1 := by
    have hbij : U = ⋃ i ∈ (Finset.univ : Finset (Fin N)), cellInterval N i := by simp [U]
    rw [hbij, measure_biUnion_finset
      (fun i _ j _ hij => disjoint_cellInterval hN hij)
      (fun i _ => measurableSet_cellInterval N i)]
    simp_rw [volume_cellInterval hN, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    rw [← ENNReal.ofReal_nsmul, nsmul_eq_mul, mul_one_div_cancel hN_pos.ne', ENNReal.ofReal_one]
  rw [measure_sdiff hU_sub hU_meas.nullMeasurableSet (by rw [hU_vol]; exact ENNReal.one_ne_top),
    volume_boardInterval, hU_vol, tsub_self]

lemma setLIntegral_boardInterval_eq_sum_cells {N : ℕ} (hN : 0 < N) (f : ℝ → ℝ≥0∞) :
    ∫⁻ x in BoardInterval, f x ∂volume =
      ∑ i : Fin N, ∫⁻ x in cellInterval N i, f x ∂volume := by
  let U : Set ℝ := ⋃ i ∈ (Finset.univ : Finset (Fin N)), cellInterval N i
  have hU_sub : U ⊆ BoardInterval := by
    intro x hx; simp only [U, Finset.mem_univ, iUnion_true] at hx
    rcases mem_iUnion.mp hx with ⟨i, hi⟩
    exact cellInterval_subset_boardInterval hN i hi
  have hae : U =ᵐ[volume] BoardInterval := by
    refine EventuallyLE.antisymm hU_sub.eventuallyLE ?_
    exact ae_le_set.mpr (by simpa [U] using volume_boardInterval_diff_cellIntervals hN)
  rw [← setLIntegral_congr hae,
    lintegral_biUnion_finset (fun i _ j _ hij => disjoint_cellInterval hN hij)
      (fun i _ => measurableSet_cellInterval N i)]

/-- Build a `ProbabilityMeasure BoardSquare` from a nonnegative measurable density on `ℝ × ℝ`
whose horizontal slices on `BoardInterval` integrate to `1` a.e. -/
noncomputable def densityToProb (d : ℝ × ℝ → ℝ≥0) (hd_meas : Measurable d)
    (hrow : ∀ᵐ x ∂(volume.restrict BoardInterval),
      ∫⁻ y in BoardInterval, (d (x, y) : ℝ≥0∞) ∂volume = 1) :
    ProbabilityMeasure BoardSquare :=
  ⟨boardLebesgue.withDensity (fun p => (d p.1 : ℝ≥0∞)), by
    constructor
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      lintegral_boardLebesgue (H := fun z => (d z : ℝ≥0∞)) hd_meas.coe_nnreal_ennreal,
      lintegral_congr_ae hrow, lintegral_const, Measure.restrict_apply_univ,
      volume_boardInterval, one_mul]⟩

lemma isPermuton_densityToProb (d : ℝ × ℝ → ℝ≥0) (hd_meas : Measurable d)
    (hrow : ∀ᵐ x ∂(volume.restrict BoardInterval),
      ∫⁻ y in BoardInterval, (d (x, y) : ℝ≥0∞) ∂volume = 1)
    (hcol : ∀ᵐ y ∂(volume.restrict BoardInterval),
      ∫⁻ x in BoardInterval, (d (x, y) : ℝ≥0∞) ∂volume = 1) :
    IsPermuton (densityToProb d hd_meas hrow) := by
  intro a b ha hab hb
  have hIcc_sub : Set.Icc a b ⊆ BoardInterval := fun u hu => ⟨ha.trans hu.1, hu.2.trans hb⟩
  have hmeas_E1 : MeasurableSet {p : BoardSquare | a ≤ p.1.1 ∧ p.1.1 ≤ b} :=
    (isClosed_le continuous_const (continuous_fst.comp continuous_subtype_val)).inter
      (isClosed_le (continuous_fst.comp continuous_subtype_val) continuous_const)
      |>.measurableSet
  have hmeas_E2 : MeasurableSet {p : BoardSquare | a ≤ p.1.2 ∧ p.1.2 ≤ b} :=
    (isClosed_le continuous_const (continuous_snd.comp continuous_subtype_val)).inter
      (isClosed_le (continuous_snd.comp continuous_subtype_val) continuous_const)
      |>.measurableSet
  refine ⟨?_, ?_⟩
  · change boardLebesgue.withDensity (fun p => (d p.1 : ℝ≥0∞))
        {p : BoardSquare | a ≤ p.1.1 ∧ p.1.1 ≤ b} = ENNReal.ofReal (b - a)
    rw [withDensity_apply _ hmeas_E1, ← lintegral_indicator hmeas_E1]
    have hrew : (fun p : BoardSquare =>
        ({p : BoardSquare | a ≤ p.1.1 ∧ p.1.1 ≤ b}).indicator (fun q => (d q.1 : ℝ≥0∞)) p) =
        fun p => ((Set.Icc a b).indicator (1 : ℝ → ℝ≥0∞) p.1.1) * (d p.1 : ℝ≥0∞) := by
      ext p
      by_cases hp : p.1.1 ∈ Set.Icc a b
      · have hp' : p ∈ {q : BoardSquare | a ≤ q.1.1 ∧ q.1.1 ≤ b} := hp
        simp [hp, hp']
      · have hp' : p ∉ {q : BoardSquare | a ≤ q.1.1 ∧ q.1.1 ≤ b} := hp
        simp [hp, hp']
    rw [hrew, lintegral_boardLebesgue
      (H := fun z : ℝ × ℝ => (Set.Icc a b).indicator (1 : ℝ → ℝ≥0∞) z.1 * (d z : ℝ≥0∞))
      (((measurable_one.indicator measurableSet_Icc).comp measurable_fst).mul
        hd_meas.coe_nnreal_ennreal)]
    have hae : ∀ᵐ x ∂(volume.restrict BoardInterval),
        ∫⁻ y in BoardInterval,
          (Set.Icc a b).indicator (1 : ℝ → ℝ≥0∞) x * (d (x, y) : ℝ≥0∞) ∂volume =
        (Set.Icc a b).indicator (1 : ℝ → ℝ≥0∞) x := by
      filter_upwards [hrow] with x hx
      rw [lintegral_const_mul _ (by fun_prop), hx, mul_one]
    rw [lintegral_congr_ae hae, lintegral_indicator measurableSet_Icc,
      Measure.restrict_restrict measurableSet_Icc, inter_eq_self_of_subset_left hIcc_sub]
    simp [Real.volume_Icc]
  · change boardLebesgue.withDensity (fun p => (d p.1 : ℝ≥0∞))
        {p : BoardSquare | a ≤ p.1.2 ∧ p.1.2 ≤ b} = ENNReal.ofReal (b - a)
    rw [withDensity_apply _ hmeas_E2, ← lintegral_indicator hmeas_E2]
    have hrew : (fun p : BoardSquare =>
        ({p : BoardSquare | a ≤ p.1.2 ∧ p.1.2 ≤ b}).indicator (fun q => (d q.1 : ℝ≥0∞)) p) =
        fun p => ((Set.Icc a b).indicator (1 : ℝ → ℝ≥0∞) p.1.2) * (d p.1 : ℝ≥0∞) := by
      ext p
      by_cases hp : p.1.2 ∈ Set.Icc a b
      · have hp' : p ∈ {q : BoardSquare | a ≤ q.1.2 ∧ q.1.2 ≤ b} := hp
        simp [hp, hp']
      · have hp' : p ∉ {q : BoardSquare | a ≤ q.1.2 ∧ q.1.2 ≤ b} := hp
        simp [hp, hp']
    rw [hrew, lintegral_boardLebesgue_swap
      (H := fun z : ℝ × ℝ => (Set.Icc a b).indicator (1 : ℝ → ℝ≥0∞) z.2 * (d z : ℝ≥0∞))
      (((measurable_one.indicator measurableSet_Icc).comp measurable_snd).mul
        hd_meas.coe_nnreal_ennreal)]
    have hae : ∀ᵐ y ∂(volume.restrict BoardInterval),
        ∫⁻ x in BoardInterval,
          (Set.Icc a b).indicator (1 : ℝ → ℝ≥0∞) y * (d (x, y) : ℝ≥0∞) ∂volume =
        (Set.Icc a b).indicator (1 : ℝ → ℝ≥0∞) y := by
      filter_upwards [hcol] with y hy
      rw [lintegral_const_mul _ (by fun_prop), hy, mul_one]
    rw [lintegral_congr_ae hae, lintegral_indicator measurableSet_Icc,
      Measure.restrict_restrict measurableSet_Icc, inter_eq_self_of_subset_left hIcc_sub]
    simp [Real.volume_Icc]

/-- The `N`-step density on `ℝ × ℝ` taking value `A i j` on each open cell
`cellInterval N i ×ˢ cellInterval N j` and `0` on grid lines / outside `[-1/2, 1/2]²`. -/
noncomputable def stepDensity (N : ℕ) (A : Fin N → Fin N → ℝ≥0) (z : ℝ × ℝ) : ℝ≥0 :=
  ∑ i : Fin N, ∑ j : Fin N,
    (cellInterval N i ×ˢ cellInterval N j).indicator (fun _ => A i j) z

lemma measurable_stepDensity (N : ℕ) (A : Fin N → Fin N → ℝ≥0) :
    Measurable (stepDensity N A) := by
  refine Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ => ?_
  exact measurable_const.indicator
    ((measurableSet_cellInterval N i).prod (measurableSet_cellInterval N j))

lemma stepDensity_eq_on_cell {N : ℕ} (hN : 0 < N) (A : Fin N → Fin N → ℝ≥0)
    (i j : Fin N) {z : ℝ × ℝ} (hz : z ∈ cellInterval N i ×ˢ cellInterval N j) :
    stepDensity N A z = A i j := by
  dsimp [stepDensity]
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single j]
    · simp [hz]
    · intro j' _ hjj'
      have hdisj := disjoint_cellInterval hN hjj'.symm
      have hz2 : z.2 ∉ cellInterval N j' := Set.disjoint_left.mp hdisj hz.2
      have hnot : z ∉ cellInterval N i ×ˢ cellInterval N j' := fun h => hz2 h.2
      simp [hnot]
    · simp
  · intro i' _ hii'
    refine Finset.sum_eq_zero fun j' _ => ?_
    have hdisj := disjoint_cellInterval hN hii'.symm
    have hz1 : z.1 ∉ cellInterval N i' := Set.disjoint_left.mp hdisj hz.1
    have hnot : z ∉ cellInterval N i' ×ˢ cellInterval N j' := fun h => hz1 h.1
    simp [hnot]
  · simp

lemma stepDensity_row_ae {N : ℕ} (hN : 0 < N) (A : Fin N → Fin N → ℝ≥0)
    (hrow_sum : ∀ i : Fin N, ∑ j : Fin N, A i j = (N : ℝ≥0)) :
    ∀ᵐ x ∂(volume.restrict BoardInterval),
      ∫⁻ y in BoardInterval, (stepDensity N A (x, y) : ℝ≥0∞) ∂volume = 1 := by
  rw [ae_restrict_iff' measurableSet_boardInterval]
  have hnull : (BoardInterval \ ⋃ i : Fin N, cellInterval N i)ᶜ ∈ ae volume :=
    compl_mem_ae_iff.mpr (volume_boardInterval_diff_cellIntervals hN)
  filter_upwards [hnull] with x hx hxb
  have hxU : x ∈ ⋃ i : Fin N, cellInterval N i := by
    by_contra hnot
    exact hx ⟨hxb, hnot⟩
  rcases mem_iUnion.mp hxU with ⟨i, hxi⟩
  rw [setLIntegral_boardInterval_eq_sum_cells hN]
  have hsum : (∑ j : Fin N, ∫⁻ y in cellInterval N j, (stepDensity N A (x, y) : ℝ≥0∞) ∂volume) =
      ∑ j : Fin N, (A i j : ℝ≥0∞) * ENNReal.ofReal (1 / (N : ℝ)) := by
    refine Finset.sum_congr rfl fun j _ => ?_
    have hcongr : ∀ y ∈ cellInterval N j, (stepDensity N A (x, y) : ℝ≥0∞) = (A i j : ℝ≥0∞) := by
      intro y hy
      exact congrArg ((↑) : ℝ≥0 → ℝ≥0∞)
        (stepDensity_eq_on_cell hN A i j (z := (x, y)) ⟨hxi, hy⟩)
    rw [setLIntegral_congr_fun (measurableSet_cellInterval N j) (fun y hy => hcongr y hy),
      lintegral_const, Measure.restrict_apply_univ, volume_cellInterval hN j]
  rw [hsum, ← Finset.sum_mul, ← ENNReal.ofNNReal_finsetSum, hrow_sum i]
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  rw [← ENNReal.ofReal_coe_nnreal, NNReal.coe_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg N), mul_one_div_cancel hN_pos.ne', ENNReal.ofReal_one]

lemma stepDensity_col_ae {N : ℕ} (hN : 0 < N) (A : Fin N → Fin N → ℝ≥0)
    (hcol_sum : ∀ j : Fin N, ∑ i : Fin N, A i j = (N : ℝ≥0)) :
    ∀ᵐ y ∂(volume.restrict BoardInterval),
      ∫⁻ x in BoardInterval, (stepDensity N A (x, y) : ℝ≥0∞) ∂volume = 1 := by
  have hswap : ∀ x y : ℝ, stepDensity N A (x, y) = stepDensity N (fun j i => A i j) (y, x) := by
    intro x y
    dsimp [stepDensity]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    by_cases h : x ∈ cellInterval N i ∧ y ∈ cellInterval N j
    · have h1 : (x, y) ∈ cellInterval N i ×ˢ cellInterval N j := h
      have h2 : (y, x) ∈ cellInterval N j ×ˢ cellInterval N i := ⟨h.2, h.1⟩
      simp [h1, h2]
    · have h1 : (x, y) ∉ cellInterval N i ×ˢ cellInterval N j := h
      have h2 : (y, x) ∉ cellInterval N j ×ˢ cellInterval N i := fun h' => h ⟨h'.2, h'.1⟩
      simp [h1, h2]
  filter_upwards [stepDensity_row_ae hN (fun j i => A i j) hcol_sum] with y hy
  simpa only [hswap] using hy

lemma isNStepPermuton_stepDensity {N : ℕ} (hN : 0 < N) (A : Fin N → Fin N → ℝ≥0)
    (hrow_sum : ∀ i : Fin N, ∑ j : Fin N, A i j = (N : ℝ≥0))
    (hcol_sum : ∀ j : Fin N, ∑ i : Fin N, A i j = (N : ℝ≥0)) :
    IsNStepPermuton N
      (densityToProb (stepDensity N A) (measurable_stepDensity N A)
        (stepDensity_row_ae hN A hrow_sum)) := by
  refine ⟨hN, isPermuton_densityToProb (stepDensity N A) (measurable_stepDensity N A)
    (stepDensity_row_ae hN A hrow_sum) (stepDensity_col_ae hN A hcol_sum), ?_⟩
  intro i j
  refine ⟨A i j, ?_⟩
  ext s hs
  have hsg : MeasurableSet (s ∩ gridCell N i j) := hs.inter (measurableSet_gridCell N i j)
  rw [Measure.restrict_apply hs, Measure.smul_apply, Measure.restrict_apply hs, smul_eq_mul]
  change (boardLebesgue.withDensity fun p => (stepDensity N A p.1 : ℝ≥0∞))
      (s ∩ gridCell N i j) = (A i j : ℝ≥0∞) * boardLebesgue (s ∩ gridCell N i j)
  rw [withDensity_apply _ hsg]
  have hcongr : ∀ p ∈ s ∩ gridCell N i j, (stepDensity N A p.1 : ℝ≥0∞) = (A i j : ℝ≥0∞) :=
    fun p hp => congrArg ((↑) : ℝ≥0 → ℝ≥0∞) (stepDensity_eq_on_cell hN A i j hp.2)
  rw [setLIntegral_congr_fun hsg (fun p hp => hcongr p hp), lintegral_const,
    Measure.restrict_apply_univ]

/-! ## Section 3: Simkin's `3`-Step Slack Queenon Density (`Observation 3.8`) -/

/-- Simkin's `3 × 3` slack matrix `[[0.9, 1.2, 0.9], [1.2, 0.6, 1.2], [0.9, 1.2, 0.9]]`
(Section 3.2, Observation 3.8), whose row and column sums equal `3` and whose diagonal sums are at
most `2.4 = (4/5) * 3`. -/
noncomputable def kappaMatrix (i j : Fin 3) : ℝ≥0 :=
  match i.1, j.1 with
  | 0, 0 => (9 : ℝ≥0) / 10
  | 0, 1 => (12 : ℝ≥0) / 10
  | 0, 2 => (9 : ℝ≥0) / 10
  | 1, 0 => (12 : ℝ≥0) / 10
  | 1, 1 => (6 : ℝ≥0) / 10
  | 1, 2 => (12 : ℝ≥0) / 10
  | 2, 0 => (9 : ℝ≥0) / 10
  | 2, 1 => (12 : ℝ≥0) / 10
  | _, _ => (9 : ℝ≥0) / 10

lemma kappaMatrix_row_sum (i : Fin 3) : ∑ j : Fin 3, kappaMatrix i j = 3 := by
  rw [Fin.sum_univ_three]
  fin_cases i <;> dsimp [kappaMatrix] <;> ext <;> push_cast <;> norm_num

lemma kappaMatrix_col_sum (j : Fin 3) : ∑ i : Fin 3, kappaMatrix i j = 3 := by
  rw [Fin.sum_univ_three]
  fin_cases j <;> dsimp [kappaMatrix] <;> ext <;> push_cast <;> norm_num

lemma kappaMatrix_rev_col (i j : Fin 3) :
    kappaMatrix i ⟨2 - j.1, by omega⟩ = kappaMatrix i j := by
  fin_cases i <;> fin_cases j <;> rfl

/-- Simkin's `3`-step slack density `κ` on `ℝ × ℝ`. -/
noncomputable abbrev kappaDensity : ℝ × ℝ → ℝ≥0 :=
  stepDensity 3 kappaMatrix

lemma kappaDensity_neg_snd (x y : ℝ) : kappaDensity (x, -y) = kappaDensity (x, y) := by
  dsimp [kappaDensity, stepDensity]
  refine Finset.sum_congr rfl fun i _ => ?_
  let rev : Fin 3 ≃ Fin 3 :=
    { toFun := fun j => ⟨2 - j.1, by omega⟩
      invFun := fun j => ⟨2 - j.1, by omega⟩
      left_inv := fun j => by ext; dsimp; omega
      right_inv := fun j => by ext; dsimp; omega }
  rw [← Equiv.sum_comp rev]
  refine Finset.sum_congr rfl fun j _ => ?_
  dsimp [rev]
  rw [kappaMatrix_rev_col i j]
  have hiff : -y ∈ cellInterval 3 ⟨2 - j.1, by omega⟩ ↔ y ∈ cellInterval 3 j := by
    fin_cases j <;> simp only [cellInterval, Set.mem_Ioo] <;> norm_num <;>
      constructor <;> intro h <;> constructor <;> linarith
  by_cases hx : x ∈ cellInterval 3 i <;> by_cases hy : y ∈ cellInterval 3 j
  · have h1 : (x, -y) ∈ cellInterval 3 i ×ˢ cellInterval 3 ⟨2 - j.1, by omega⟩ :=
      ⟨hx, hiff.mpr hy⟩
    have h2 : (x, y) ∈ cellInterval 3 i ×ˢ cellInterval 3 j := ⟨hx, hy⟩
    rw [indicator_of_mem h1, indicator_of_mem h2]
  · have h1 : (x, -y) ∉ cellInterval 3 i ×ˢ cellInterval 3 ⟨2 - j.1, by omega⟩ :=
      fun h => hy (hiff.mp h.2)
    have h2 : (x, y) ∉ cellInterval 3 i ×ˢ cellInterval 3 j := fun h => hy h.2
    rw [indicator_of_notMem h1, indicator_of_notMem h2]
  · have h1 : (x, -y) ∉ cellInterval 3 i ×ˢ cellInterval 3 ⟨2 - j.1, by omega⟩ :=
      fun h => hx h.1
    have h2 : (x, y) ∉ cellInterval 3 i ×ˢ cellInterval 3 j := fun h => hx h.1
    rw [indicator_of_notMem h1, indicator_of_notMem h2]
  · have h1 : (x, -y) ∉ cellInterval 3 i ×ˢ cellInterval 3 ⟨2 - j.1, by omega⟩ :=
      fun h => hx h.1
    have h2 : (x, y) ∉ cellInterval 3 i ×ˢ cellInterval 3 j := fun h => hx h.1
    rw [indicator_of_notMem h1, indicator_of_notMem h2]

lemma cellInterval_three_mul_subset {m : ℕ} (hm : 0 < m) (i : Fin (3 * m)) :
    cellInterval (3 * m) i ⊆ cellInterval 3 ⟨i.1 / m, Nat.div_lt_of_lt_mul (by linarith [i.2])⟩ := by
  intro x hx
  rcases hx with ⟨hx1, hx2⟩
  have h3m_pos : (0 : ℝ) < ((3 * m : ℕ) : ℝ) := by positivity
  have hlo_nat : (i.1 / m) * m ≤ i.1 := Nat.div_mul_le_self i.1 m
  have hhi_nat : i.1 + 1 ≤ (i.1 / m + 1) * m := by
    have hlt : i.1 < (i.1 / m + 1) * m := by
      have h1 := Nat.div_add_mod i.1 m
      have h2 := Nat.mod_lt i.1 hm
      nlinarith
    exact Nat.succ_le_of_lt hlt
  have hlo : ((i.1 / m : ℕ) : ℝ) / 3 ≤ (i : ℝ) / ((3 * m : ℕ) : ℝ) := by
    rw [div_le_div_iff₀ (by norm_num) h3m_pos]
    have hcast : ((i.1 / m : ℕ) : ℝ) * (m : ℝ) ≤ (i : ℝ) := by exact_mod_cast hlo_nat
    push_cast
    linarith
  have hhi : ((i : ℝ) + 1) / ((3 * m : ℕ) : ℝ) ≤ (((i.1 / m : ℕ) : ℝ) + 1) / 3 := by
    rw [div_le_div_iff₀ h3m_pos (by norm_num)]
    have hcast : (i : ℝ) + 1 ≤ (((i.1 / m : ℕ) : ℝ) + 1) * (m : ℝ) := by exact_mod_cast hhi_nat
    push_cast
    linarith
  exact ⟨by linarith, by linarith⟩

lemma kappaDensity_eq_on_refined_cell {m : ℕ} (hm : 0 < m) (i j : Fin (3 * m))
    {z : ℝ × ℝ} (hz : z ∈ cellInterval (3 * m) i ×ˢ cellInterval (3 * m) j) :
    kappaDensity z =
      kappaMatrix ⟨i.1 / m, Nat.div_lt_of_lt_mul (by linarith [i.2])⟩
        ⟨j.1 / m, Nat.div_lt_of_lt_mul (by linarith [j.2])⟩ :=
  stepDensity_eq_on_cell (by norm_num) kappaMatrix _ _
    ⟨cellInterval_three_mul_subset hm i hz.1, cellInterval_three_mul_subset hm j hz.2⟩

private noncomputable def cellSliceLen (u v s : ℝ) : ℝ :=
  max 0 (min (u + 1 / 3) (s - v) - max u (s - (v + 1 / 3)))

private lemma cellSliceLen_nonneg (u v s : ℝ) : 0 ≤ cellSliceLen u v s :=
  le_max_left _ _

private lemma cellSliceLen_le_tent (u v s : ℝ) :
    cellSliceLen u v s ≤ max 0 (1 / 3 - |s - (u + v + 1 / 3)|) := by
  dsimp [cellSliceLen]
  refine max_le (le_max_left _ _) (le_max_of_le_right ?_)
  have hmin1 : min (u + 1 / 3) (s - v) ≤ u + 1 / 3 := min_le_left _ _
  have hmin2 : min (u + 1 / 3) (s - v) ≤ s - v := min_le_right _ _
  have hmax1 : u ≤ max u (s - (v + 1 / 3)) := le_max_left _ _
  have hmax2 : s - (v + 1 / 3) ≤ max u (s - (v + 1 / 3)) := le_max_right _ _
  rcases le_total 0 (s - (u + v + 1 / 3)) with hpos | hneg
  · rw [abs_of_nonneg hpos]; linarith
  · rw [abs_of_nonpos hneg]; linarith

private lemma five_tent_sum_le (s : ℝ) :
    max 0 (1 / 3 - |s - (-2 / 3)|) +
      max 0 (1 / 3 - |s - (-1 / 3)|) +
      max 0 (1 / 3 - |s - 0|) +
      max 0 (1 / 3 - |s - (1 / 3)|) +
      max 0 (1 / 3 - |s - (2 / 3)|) ≤ 1 / 3 := by
  have hat_zero_right : ∀ c : ℝ, s ≤ c - 1 / 3 → max 0 (1 / 3 - |s - c|) = 0 := by
    intro c hc
    have hneg : s - c ≤ 0 := by linarith
    rw [abs_of_nonpos hneg, max_eq_left]
    linarith
  have hat_zero_left : ∀ c : ℝ, c + 1 / 3 ≤ s → max 0 (1 / 3 - |s - c|) = 0 := by
    intro c hc
    have hpos : 0 ≤ s - c := by linarith
    rw [abs_of_nonneg hpos, max_eq_left]
    linarith
  have hat_le : ∀ c : ℝ, max 0 (1 / 3 - |s - c|) ≤ 1 / 3 := by
    intro c
    have h0 : 0 ≤ |s - c| := abs_nonneg _
    exact max_le (by norm_num) (by linarith)
  rcases le_total s (-2 / 3) with h1 | h1
  · rw [hat_zero_right (-1 / 3) (by linarith), hat_zero_right 0 (by linarith),
      hat_zero_right (1 / 3) (by linarith), hat_zero_right (2 / 3) (by linarith)]
    linarith [hat_le (-2 / 3)]
  · rcases le_total s (-1 / 3) with h2 | h2
    · rw [hat_zero_right 0 (by linarith), hat_zero_right (1 / 3) (by linarith),
        hat_zero_right (2 / 3) (by linarith)]
      have ha : max 0 (1 / 3 - |s - (-2 / 3)|) = -1 / 3 - s := by
        rw [abs_of_nonneg (by linarith), max_eq_right (by linarith)]; ring
      have hb : max 0 (1 / 3 - |s - (-1 / 3)|) = s + 2 / 3 := by
        rw [abs_of_nonpos (by linarith), max_eq_right (by linarith)]; ring
      linarith
    · rcases le_total s 0 with h3 | h3
      · rw [hat_zero_left (-2 / 3) (by linarith),
          hat_zero_right (1 / 3) (by linarith), hat_zero_right (2 / 3) (by linarith)]
        have ha : max 0 (1 / 3 - |s - (-1 / 3)|) = -s := by
          rw [abs_of_nonneg (by linarith), max_eq_right (by linarith)]; ring
        have hb : max 0 (1 / 3 - |s - 0|) = s + 1 / 3 := by
          rw [abs_of_nonpos (by linarith), max_eq_right (by linarith)]; ring
        linarith
      · rcases le_total s (1 / 3) with h4 | h4
        · rw [hat_zero_left (-2 / 3) (by linarith), hat_zero_left (-1 / 3) (by linarith),
            hat_zero_right (2 / 3) (by linarith)]
          have ha : max 0 (1 / 3 - |s - 0|) = 1 / 3 - s := by
            rw [abs_of_nonneg (by linarith), max_eq_right (by linarith)]; ring
          have hb : max 0 (1 / 3 - |s - (1 / 3)|) = s := by
            rw [abs_of_nonpos (by linarith), max_eq_right (by linarith)]; ring
          linarith
        · rcases le_total s (2 / 3) with h5 | h5
          · rw [hat_zero_left (-2 / 3) (by linarith), hat_zero_left (-1 / 3) (by linarith),
              hat_zero_left 0 (by linarith)]
            have ha : max 0 (1 / 3 - |s - (1 / 3)|) = 2 / 3 - s := by
              rw [abs_of_nonneg (by linarith), max_eq_right (by linarith)]; ring
            have hb : max 0 (1 / 3 - |s - (2 / 3)|) = s - 1 / 3 := by
              rw [abs_of_nonpos (by linarith), max_eq_right (by linarith)]; ring
            linarith
          · rw [hat_zero_left (-2 / 3) (by linarith), hat_zero_left (-1 / 3) (by linarith),
              hat_zero_left 0 (by linarith), hat_zero_left (1 / 3) (by linarith)]
            linarith [hat_le (2 / 3)]

private lemma kappa_slice_sum_le (s : ℝ) :
    ∑ i : Fin 3, ∑ j : Fin 3,
      (kappaMatrix i j : ℝ) *
        cellSliceLen ((i : ℝ) / 3 - 1 / 2) ((j : ℝ) / 3 - 1 / 2) s ≤ 4 / 5 := by
  simp_rw [Fin.sum_univ_three]
  have h00 : cellSliceLen ((0 : ℝ) / 3 - 1 / 2) ((0 : ℝ) / 3 - 1 / 2) s ≤
      max 0 (1 / 3 - |s - (-2 / 3)|) := by
    convert cellSliceLen_le_tent ((0 : ℝ) / 3 - 1 / 2) ((0 : ℝ) / 3 - 1 / 2) s using 3; norm_num
  have h01 : cellSliceLen ((0 : ℝ) / 3 - 1 / 2) ((1 : ℝ) / 3 - 1 / 2) s ≤
      max 0 (1 / 3 - |s - (-1 / 3)|) := by
    convert cellSliceLen_le_tent ((0 : ℝ) / 3 - 1 / 2) ((1 : ℝ) / 3 - 1 / 2) s using 3; norm_num
  have h02 : cellSliceLen ((0 : ℝ) / 3 - 1 / 2) ((2 : ℝ) / 3 - 1 / 2) s ≤
      max 0 (1 / 3 - |s - 0|) := by
    convert cellSliceLen_le_tent ((0 : ℝ) / 3 - 1 / 2) ((2 : ℝ) / 3 - 1 / 2) s using 3; norm_num
  have h10 : cellSliceLen ((1 : ℝ) / 3 - 1 / 2) ((0 : ℝ) / 3 - 1 / 2) s ≤
      max 0 (1 / 3 - |s - (-1 / 3)|) := by
    convert cellSliceLen_le_tent ((1 : ℝ) / 3 - 1 / 2) ((0 : ℝ) / 3 - 1 / 2) s using 3; norm_num
  have h11 : cellSliceLen ((1 : ℝ) / 3 - 1 / 2) ((1 : ℝ) / 3 - 1 / 2) s ≤
      max 0 (1 / 3 - |s - 0|) := by
    convert cellSliceLen_le_tent ((1 : ℝ) / 3 - 1 / 2) ((1 : ℝ) / 3 - 1 / 2) s using 3; norm_num
  have h12 : cellSliceLen ((1 : ℝ) / 3 - 1 / 2) ((2 : ℝ) / 3 - 1 / 2) s ≤
      max 0 (1 / 3 - |s - (1 / 3)|) := by
    convert cellSliceLen_le_tent ((1 : ℝ) / 3 - 1 / 2) ((2 : ℝ) / 3 - 1 / 2) s using 3; norm_num
  have h20 : cellSliceLen ((2 : ℝ) / 3 - 1 / 2) ((0 : ℝ) / 3 - 1 / 2) s ≤
      max 0 (1 / 3 - |s - 0|) := by
    convert cellSliceLen_le_tent ((2 : ℝ) / 3 - 1 / 2) ((0 : ℝ) / 3 - 1 / 2) s using 3; norm_num
  have h21 : cellSliceLen ((2 : ℝ) / 3 - 1 / 2) ((1 : ℝ) / 3 - 1 / 2) s ≤
      max 0 (1 / 3 - |s - (1 / 3)|) := by
    convert cellSliceLen_le_tent ((2 : ℝ) / 3 - 1 / 2) ((1 : ℝ) / 3 - 1 / 2) s using 3; norm_num
  have h22 : cellSliceLen ((2 : ℝ) / 3 - 1 / 2) ((2 : ℝ) / 3 - 1 / 2) s ≤
      max 0 (1 / 3 - |s - (2 / 3)|) := by
    convert cellSliceLen_le_tent ((2 : ℝ) / 3 - 1 / 2) ((2 : ℝ) / 3 - 1 / 2) s using 3; norm_num
  have htent := five_tent_sum_le s
  have ht1 : (0 : ℝ) ≤ max 0 (1 / 3 - |s - (-2 / 3)|) := le_max_left _ _
  have ht5 : (0 : ℝ) ≤ max 0 (1 / 3 - |s - (2 / 3)|) := le_max_left _ _
  dsimp [kappaMatrix]
  push_cast
  linarith

private lemma cell_plus_strip_integral (i j : Fin 3) (a b : ℝ) :
    ∫⁻ x in cellInterval 3 i,
        ∫⁻ y in cellInterval 3 j,
          (Set.Icc a b).indicator (1 : ℝ → ℝ≥0∞) (x + y) ∂volume ∂volume =
      ∫⁻ s in Set.Icc a b,
        ENNReal.ofReal (cellSliceLen ((i : ℝ) / 3 - 1 / 2) ((j : ℝ) / 3 - 1 / 2) s) ∂volume := by
  let u : ℝ := (i : ℝ) / 3 - 1 / 2
  let v : ℝ := (j : ℝ) / 3 - 1 / 2
  have hci : cellInterval 3 i = Set.Ioo u (u + 1 / 3) := by
    dsimp [cellInterval, u]; congr 1; ring
  have hcj : cellInterval 3 j = Set.Ioo v (v + 1 / 3) := by
    dsimp [cellInterval, v]; congr 1; ring
  rw [hci, hcj]
  rw [← lintegral_indicator measurableSet_Ioo]
  have htrans : ∀ x : ℝ,
      ∫⁻ y in Set.Ioo v (v + 1 / 3), (Set.Icc a b).indicator (1 : ℝ → ℝ≥0∞) (x + y) ∂volume =
      ∫⁻ s : ℝ,
        (Set.Icc a b).indicator (1 : ℝ → ℝ≥0∞) s *
          (Set.Ioo v (v + 1 / 3)).indicator (1 : ℝ → ℝ≥0∞) (s - x) ∂volume := by
    intro x
    rw [← lintegral_indicator measurableSet_Ioo]
    let G : ℝ → ℝ≥0∞ := fun s =>
      (Set.Icc a b).indicator (1 : ℝ → ℝ≥0∞) s *
        (Set.Ioo v (v + 1 / 3)).indicator (1 : ℝ → ℝ≥0∞) (s - x)
    have hrew : (fun y : ℝ =>
        (Set.Ioo v (v + 1 / 3)).indicator
          (fun y => (Set.Icc a b).indicator (1 : ℝ → ℝ≥0∞) (x + y)) y) =
        fun y => G (x + y) := by
      ext y
      dsimp [G]
      have hsub : x + y - x = y := by ring
      rw [hsub]
      by_cases hy : y ∈ Set.Ioo v (v + 1 / 3) <;> by_cases hs : x + y ∈ Set.Icc a b
      · rw [indicator_of_mem hy, indicator_of_mem hs, indicator_of_mem hy]; simp
      · rw [indicator_of_mem hy, indicator_of_notMem hs]; simp
      · rw [indicator_of_notMem hy, indicator_of_notMem hy]; simp
      · rw [indicator_of_notMem hy, indicator_of_notMem hy]; simp
    rw [hrew, lintegral_add_left_eq_self G x]
  have router :
      (∫⁻ x : ℝ,
        (Set.Ioo u (u + 1 / 3)).indicator
          (fun x => ∫⁻ y in Set.Ioo v (v + 1 / 3),
            (Set.Icc a b).indicator (1 : ℝ → ℝ≥0∞) (x + y) ∂volume) x ∂volume) =
      ∫⁻ x : ℝ, ∫⁻ s : ℝ,
        (Set.Ioo u (u + 1 / 3)).indicator (1 : ℝ → ℝ≥0∞) x *
          ((Set.Icc a b).indicator (1 : ℝ → ℝ≥0∞) s *
            (Set.Ioo v (v + 1 / 3)).indicator (1 : ℝ → ℝ≥0∞) (s - x)) ∂volume ∂volume := by
    refine lintegral_congr fun x => ?_
    by_cases hx : x ∈ Set.Ioo u (u + 1 / 3)
    · rw [indicator_of_mem hx, htrans x]
      refine lintegral_congr fun s => ?_
      rw [indicator_of_mem hx, Pi.one_apply, one_mul]
    · rw [indicator_of_notMem hx]
      simp only [indicator_of_notMem hx, zero_mul, lintegral_const, zero_mul]
  rw [router, lintegral_lintegral_swap (by
    refine Measurable.aemeasurable ?_
    exact ((measurable_one.indicator measurableSet_Ioo).comp measurable_fst).mul
      (((measurable_one.indicator measurableSet_Icc).comp measurable_snd).mul
        ((measurable_one.indicator measurableSet_Ioo).comp
          (measurable_snd.sub measurable_fst))))]
  rw [← lintegral_indicator measurableSet_Icc]
  refine lintegral_congr fun s => ?_
  by_cases hs : s ∈ Set.Icc a b
  · have hset : (fun x : ℝ =>
        (Set.Ioo u (u + 1 / 3)).indicator (1 : ℝ → ℝ≥0∞) x *
          ((Set.Icc a b).indicator (1 : ℝ → ℝ≥0∞) s *
            (Set.Ioo v (v + 1 / 3)).indicator (1 : ℝ → ℝ≥0∞) (s - x))) =
        (Set.Ioo (max u (s - (v + 1 / 3))) (min (u + 1 / 3) (s - v))).indicator 1 := by
      ext x
      rw [indicator_of_mem hs, Pi.one_apply, one_mul]
      have hiff : (x ∈ Set.Ioo u (u + 1 / 3) ∧ s - x ∈ Set.Ioo v (v + 1 / 3)) ↔
          x ∈ Set.Ioo (max u (s - (v + 1 / 3))) (min (u + 1 / 3) (s - v)) := by
        simp only [Set.mem_Ioo, max_lt_iff, lt_min_iff]
        constructor <;> intro h <;> constructor <;> try constructor <;> linarith
      by_cases hx1 : x ∈ Set.Ioo u (u + 1 / 3) <;>
        by_cases hx2 : s - x ∈ Set.Ioo v (v + 1 / 3)
      · have hmem : x ∈ Set.Ioo (max u (s - (v + 1 / 3))) (min (u + 1 / 3) (s - v)) :=
          hiff.mp ⟨hx1, hx2⟩
        rw [indicator_of_mem hx1, indicator_of_mem hx2, indicator_of_mem hmem]; simp
      · have hnmem : x ∉ Set.Ioo (max u (s - (v + 1 / 3))) (min (u + 1 / 3) (s - v)) :=
          fun h => hx2 (hiff.mpr h).2
        rw [indicator_of_mem hx1, indicator_of_notMem hx2, indicator_of_notMem hnmem]; simp
      · have hnmem : x ∉ Set.Ioo (max u (s - (v + 1 / 3))) (min (u + 1 / 3) (s - v)) :=
          fun h => hx1 (hiff.mpr h).1
        rw [indicator_of_notMem hx1, indicator_of_notMem hnmem]; simp
      · have hnmem : x ∉ Set.Ioo (max u (s - (v + 1 / 3))) (min (u + 1 / 3) (s - v)) :=
          fun h => hx1 (hiff.mpr h).1
        rw [indicator_of_notMem hx1, indicator_of_notMem hnmem]; simp
    rw [hset, indicator_of_mem hs, lintegral_indicator_one measurableSet_Ioo, Real.volume_Ioo]
    dsimp [cellSliceLen, u, v]
    rw [ENNReal.ofReal_max, ENNReal.ofReal_zero, zero_max]
  · simp only [indicator_of_notMem hs, zero_mul, mul_zero, lintegral_const]

lemma kappaDensity_plus_strip_le (a b : ℝ) :
    ∫⁻ p : BoardSquare,
        ({q : BoardSquare | a ≤ q.1.1 + q.1.2 ∧ q.1.1 + q.1.2 ≤ b}).indicator
          (fun q => (kappaDensity q.1 : ℝ≥0∞)) p ∂boardLebesgue ≤
      ENNReal.ofReal ((4 / 5 : ℝ) * (b - a)) := by
  have hrew : (fun p : BoardSquare =>
      ({q : BoardSquare | a ≤ q.1.1 + q.1.2 ∧ q.1.1 + q.1.2 ≤ b}).indicator
        (fun q => (kappaDensity q.1 : ℝ≥0∞)) p) =
      fun p => (kappaDensity p.1 : ℝ≥0∞) *
        (Set.Icc a b).indicator (1 : ℝ → ℝ≥0∞) (p.1.1 + p.1.2) := by
    ext p
    by_cases hp : p.1.1 + p.1.2 ∈ Set.Icc a b
    · have hp' : p ∈ {q : BoardSquare | a ≤ q.1.1 + q.1.2 ∧ q.1.1 + q.1.2 ≤ b} := hp
      simp [hp, hp']
    · have hp' : p ∉ {q : BoardSquare | a ≤ q.1.1 + q.1.2 ∧ q.1.1 + q.1.2 ≤ b} := hp
      simp [hp, hp']
  rw [hrew, lintegral_boardLebesgue
    (H := fun z : ℝ × ℝ =>
      (kappaDensity z : ℝ≥0∞) * (Set.Icc a b).indicator (1 : ℝ → ℝ≥0∞) (z.1 + z.2))
    ((measurable_stepDensity 3 kappaMatrix).coe_nnreal_ennreal.mul
      ((measurable_one.indicator measurableSet_Icc).comp (measurable_fst.add measurable_snd)))]
  rw [setLIntegral_boardInterval_eq_sum_cells (N := 3) (by norm_num)]
  have hcells :
      (∑ i : Fin 3, ∫⁻ x in cellInterval 3 i,
        ∫⁻ y in BoardInterval,
          (kappaDensity (x, y) : ℝ≥0∞) *
            (Set.Icc a b).indicator (1 : ℝ → ℝ≥0∞) (x + y) ∂volume ∂volume) =
      ∑ i : Fin 3, ∑ j : Fin 3, (kappaMatrix i j : ℝ≥0∞) *
        ∫⁻ s in Set.Icc a b,
          ENNReal.ofReal (cellSliceLen ((i : ℝ) / 3 - 1 / 2) ((j : ℝ) / 3 - 1 / 2) s) ∂volume := by
    refine Finset.sum_congr rfl fun i _ => ?_
    have hcongr_x : ∀ x ∈ cellInterval 3 i,
        (∫⁻ y in BoardInterval,
          (kappaDensity (x, y) : ℝ≥0∞) *
            (Set.Icc a b).indicator (1 : ℝ → ℝ≥0∞) (x + y) ∂volume) =
        ∑ j : Fin 3, (kappaMatrix i j : ℝ≥0∞) *
          ∫⁻ y in cellInterval 3 j,
            (Set.Icc a b).indicator (1 : ℝ → ℝ≥0∞) (x + y) ∂volume := by
      intro x hxi
      rw [setLIntegral_boardInterval_eq_sum_cells (N := 3) (by norm_num)]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hcongr_y : ∀ y ∈ cellInterval 3 j,
          (kappaDensity (x, y) : ℝ≥0∞) *
            (Set.Icc a b).indicator (1 : ℝ → ℝ≥0∞) (x + y) =
          (kappaMatrix i j : ℝ≥0∞) *
            (Set.Icc a b).indicator (1 : ℝ → ℝ≥0∞) (x + y) := by
        intro y hyj
        dsimp only [kappaDensity]
        rw [stepDensity_eq_on_cell (by norm_num) kappaMatrix i j (z := (x, y)) ⟨hxi, hyj⟩]
      have hm1 : Measurable fun y : ℝ => (Set.Icc a b).indicator (1 : ℝ → ℝ≥0∞) (x + y) :=
        (measurable_one.indicator measurableSet_Icc).comp (measurable_const.add measurable_id)
      rw [setLIntegral_congr_fun (measurableSet_cellInterval 3 j) (fun y hy => hcongr_y y hy),
        lintegral_const_mul _ hm1]
    have hm2 : ∀ j : Fin 3, Measurable fun x : ℝ =>
        ∫⁻ y in cellInterval 3 j, (Set.Icc a b).indicator (1 : ℝ → ℝ≥0∞) (x + y) ∂volume := by
      intro j
      exact Measurable.lintegral_prod_right'
        (f := fun p : ℝ × ℝ => (Set.Icc a b).indicator (1 : ℝ → ℝ≥0∞) (p.1 + p.2))
        ((measurable_one.indicator measurableSet_Icc).comp (measurable_fst.add measurable_snd))
    rw [setLIntegral_congr_fun (measurableSet_cellInterval 3 i) (fun x hx => hcongr_x x hx),
      lintegral_finsetSum _ (fun j _ => (hm2 j).const_mul _)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [lintegral_const_mul _ (hm2 j), cell_plus_strip_integral i j a b]
  rw [hcells]
  have hm : ∀ i j : Fin 3,
      Measurable fun s : ℝ =>
        ENNReal.ofReal (cellSliceLen ((i : ℝ) / 3 - 1 / 2) ((j : ℝ) / 3 - 1 / 2) s) := by
    intro i j; dsimp [cellSliceLen]; fun_prop
  simp_rw [← lintegral_const_mul _ (hm _ _)]
  simp_rw [← lintegral_finsetSum _ (fun j _ => (hm _ j).const_mul _)]
  rw [← lintegral_finsetSum _ (fun i _ =>
    Finset.measurable_sum _ fun j _ => (hm i j).const_mul _)]
  have hpoint : ∀ s : ℝ,
      (∑ i : Fin 3, ∑ j : Fin 3, (kappaMatrix i j : ℝ≥0∞) *
        ENNReal.ofReal (cellSliceLen ((i : ℝ) / 3 - 1 / 2) ((j : ℝ) / 3 - 1 / 2) s)) ≤
      ENNReal.ofReal (4 / 5 : ℝ) := by
    intro s
    have hrewrite :
        (∑ i : Fin 3, ∑ j : Fin 3, (kappaMatrix i j : ℝ≥0∞) *
          ENNReal.ofReal (cellSliceLen ((i : ℝ) / 3 - 1 / 2) ((j : ℝ) / 3 - 1 / 2) s)) =
        ENNReal.ofReal (∑ i : Fin 3, ∑ j : Fin 3,
          (kappaMatrix i j : ℝ) *
            cellSliceLen ((i : ℝ) / 3 - 1 / 2) ((j : ℝ) / 3 - 1 / 2) s) := by
      rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => Finset.sum_nonneg fun j _ =>
        mul_nonneg (NNReal.coe_nonneg _) (cellSliceLen_nonneg _ _ s))]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [ENNReal.ofReal_sum_of_nonneg (fun j _ =>
        mul_nonneg (NNReal.coe_nonneg _) (cellSliceLen_nonneg _ _ s))]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [ENNReal.ofReal_mul (NNReal.coe_nonneg _), ENNReal.ofReal_coe_nnreal]
    rw [hrewrite]
    exact ENNReal.ofReal_le_ofReal (kappa_slice_sum_le s)
  calc
    (∫⁻ s in Set.Icc a b,
        ∑ i : Fin 3, ∑ j : Fin 3, (kappaMatrix i j : ℝ≥0∞) *
          ENNReal.ofReal (cellSliceLen ((i : ℝ) / 3 - 1 / 2) ((j : ℝ) / 3 - 1 / 2) s) ∂volume)
        ≤ ∫⁻ _ in Set.Icc a b, ENNReal.ofReal (4 / 5 : ℝ) ∂volume :=
      lintegral_mono hpoint
    _ = ENNReal.ofReal (4 / 5 : ℝ) * ENNReal.ofReal (b - a) := by
      rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Icc]
    _ = ENNReal.ofReal ((4 / 5 : ℝ) * (b - a)) := by
      rw [← ENNReal.ofReal_mul (by norm_num)]

lemma kappaDensity_minus_strip_le (a b : ℝ) :
    ∫⁻ p : BoardSquare,
        ({q : BoardSquare | a ≤ q.1.2 - q.1.1 ∧ q.1.2 - q.1.1 ≤ b}).indicator
          (fun q => (kappaDensity q.1 : ℝ≥0∞)) p ∂boardLebesgue ≤
      ENNReal.ofReal ((4 / 5 : ℝ) * (b - a)) := by
  have hrew_minus : (fun p : BoardSquare =>
      ({q : BoardSquare | a ≤ q.1.2 - q.1.1 ∧ q.1.2 - q.1.1 ≤ b}).indicator
        (fun q => (kappaDensity q.1 : ℝ≥0∞)) p) =
      fun p => (kappaDensity p.1 : ℝ≥0∞) *
        (Set.Icc a b).indicator (1 : ℝ → ℝ≥0∞) (p.1.2 - p.1.1) := by
    ext p
    by_cases hp : p.1.2 - p.1.1 ∈ Set.Icc a b
    · have hp' : p ∈ {q : BoardSquare | a ≤ q.1.2 - q.1.1 ∧ q.1.2 - q.1.1 ≤ b} := hp
      rw [indicator_of_mem hp', indicator_of_mem hp]; simp
    · have hp' : p ∉ {q : BoardSquare | a ≤ q.1.2 - q.1.1 ∧ q.1.2 - q.1.1 ≤ b} := hp
      rw [indicator_of_notMem hp', indicator_of_notMem hp]; simp
  have hrew_plus : (fun p : BoardSquare =>
      ({q : BoardSquare | -b ≤ q.1.1 + q.1.2 ∧ q.1.1 + q.1.2 ≤ -a}).indicator
        (fun q => (kappaDensity q.1 : ℝ≥0∞)) p) =
      fun p => (kappaDensity p.1 : ℝ≥0∞) *
        (Set.Icc (-b) (-a)).indicator (1 : ℝ → ℝ≥0∞) (p.1.1 + p.1.2) := by
    ext p
    by_cases hp : p.1.1 + p.1.2 ∈ Set.Icc (-b) (-a)
    · have hp' : p ∈ {q : BoardSquare | -b ≤ q.1.1 + q.1.2 ∧ q.1.1 + q.1.2 ≤ -a} := hp
      simp [hp, hp']
    · have hp' : p ∉ {q : BoardSquare | -b ≤ q.1.1 + q.1.2 ∧ q.1.1 + q.1.2 ≤ -a} := hp
      simp [hp, hp']
  have heq :
      (∫⁻ p : BoardSquare,
        ({q : BoardSquare | a ≤ q.1.2 - q.1.1 ∧ q.1.2 - q.1.1 ≤ b}).indicator
          (fun q => (kappaDensity q.1 : ℝ≥0∞)) p ∂boardLebesgue) =
      ∫⁻ p : BoardSquare,
        ({q : BoardSquare | -b ≤ q.1.1 + q.1.2 ∧ q.1.1 + q.1.2 ≤ -a}).indicator
          (fun q => (kappaDensity q.1 : ℝ≥0∞)) p ∂boardLebesgue := by
    rw [hrew_minus, hrew_plus,
      lintegral_boardLebesgue (H := fun z : ℝ × ℝ =>
        (kappaDensity z : ℝ≥0∞) * (Set.Icc a b).indicator (1 : ℝ → ℝ≥0∞) (z.2 - z.1))
        ((measurable_stepDensity 3 kappaMatrix).coe_nnreal_ennreal.mul
          ((measurable_one.indicator measurableSet_Icc).comp (measurable_snd.sub measurable_fst))),
      lintegral_boardLebesgue (H := fun z : ℝ × ℝ =>
        (kappaDensity z : ℝ≥0∞) * (Set.Icc (-b) (-a)).indicator (1 : ℝ → ℝ≥0∞) (z.1 + z.2))
        ((measurable_stepDensity 3 kappaMatrix).coe_nnreal_ennreal.mul
          ((measurable_one.indicator measurableSet_Icc).comp (measurable_fst.add measurable_snd)))]
    refine lintegral_congr fun x => ?_
    rw [← lintegral_indicator measurableSet_boardInterval,
      ← lintegral_indicator measurableSet_boardInterval]
    let Hx : ℝ → ℝ≥0∞ := fun y =>
      BoardInterval.indicator
        (fun y => (kappaDensity (x, y) : ℝ≥0∞) *
          (Set.Icc (-b) (-a)).indicator (1 : ℝ → ℝ≥0∞) (x + y)) y
    have hneg : (fun y : ℝ =>
        BoardInterval.indicator
          (fun y => (kappaDensity (x, y) : ℝ≥0∞) *
            (Set.Icc a b).indicator (1 : ℝ → ℝ≥0∞) (y - x)) y) =
        fun y => Hx (-y) := by
      ext y
      dsimp [Hx]
      have hb_iff : -y ∈ BoardInterval ↔ y ∈ BoardInterval := by
        simp only [BoardInterval, Set.mem_Icc]; constructor <;> intro h <;> constructor <;> linarith
      have hs_iff : x + -y ∈ Set.Icc (-b) (-a) ↔ y - x ∈ Set.Icc a b := by
        simp only [Set.mem_Icc]; constructor <;> intro h <;> constructor <;> linarith
      by_cases hy : y ∈ BoardInterval
      · rw [indicator_of_mem hy, indicator_of_mem (hb_iff.mpr hy), kappaDensity_neg_snd x y]
        by_cases hs : y - x ∈ Set.Icc a b
        · rw [indicator_of_mem hs, indicator_of_mem (hs_iff.mpr hs)]; rfl
        · rw [indicator_of_notMem hs, indicator_of_notMem (fun h => hs (hs_iff.mp h))]
      · rw [indicator_of_notMem hy, indicator_of_notMem (fun h => hy (hb_iff.mp h))]
    rw [hneg, lintegral_neg_eq_self Hx]
  rw [heq]
  have hplus := kappaDensity_plus_strip_le (-b) (-a)
  have hba : (-a) - (-b) = b - a := by ring
  rwa [hba] at hplus

end SimkinQueenonClosureImpl.Results.SimkinQueenonClosure
