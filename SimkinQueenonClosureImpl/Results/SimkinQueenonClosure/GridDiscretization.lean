module

public import SimkinQueenonClosureImpl.Results.SimkinQueenonClosure.SmoothDensity

/-!
# Slack Mixing, `3m × 3m` Grid Discretization, and Weak Convergence to Arbitrary `μ ∈ Γ'`

This module completes the reverse inclusion `SubUniformPermutons ⊆ Queenons` (`Γ' ⊆ Γ`):
1. Mixes `gDensity μ ε` with weight `6ε` of Simkin's `3`-step slack density `kappaDensity`,
   creating `(1 - ε/5 - 6ε²)` diagonal slack.
2. Averages the continuous part onto a `3m × 3m` grid (`m = ⌈20 / ε³⌉ + 1`), keeping `kappaDensity`
   exact on refined open `3m`-cells while keeping the grid-averaging error within `ε / 10`
   uniformly on open cells (and hence almost everywhere with respect to `boardLebesgue`, since
   `stepDensity` vanishes on grid lines), yielding genuine `(3m)`-step queenons in `StepQueenons`.
3. Shows weak convergence of the resulting sequence (`ε_n = 1 / (n + 100)`) to `μ`.
-/

@[expose] public section

namespace SimkinQueenonClosureImpl.Results.SimkinQueenonClosure

open MeasureTheory Set Filter
open scoped Topology ENNReal NNReal

/-! ## Section 1: Cell Integrals and Cell-Average Matrices on `N × N` Grids -/

lemma setLIntegral_gridCell {N : ℕ} (i j : Fin N) {H : ℝ × ℝ → ℝ≥0∞} (hH : Measurable H) :
    ∫⁻ p in gridCell N i j, H p.1 ∂boardLebesgue =
      ∫⁻ x in cellInterval N i, ∫⁻ y in cellInterval N j, H (x, y) ∂volume ∂volume := by
  rw [← lintegral_indicator (measurableSet_gridCell N i j)]
  have hrew : (fun p : BoardSquare => (gridCell N i j).indicator (fun q => H q.1) p) =
      fun p => ((cellInterval N i ×ˢ cellInterval N j).indicator H) p.1 := by
    ext p
    by_cases hp : p.1 ∈ cellInterval N i ×ˢ cellInterval N j
    · have hp' : p ∈ gridCell N i j := hp
      rw [indicator_of_mem hp', indicator_of_mem hp]
    · have hp' : p ∉ gridCell N i j := hp
      rw [indicator_of_notMem hp', indicator_of_notMem hp]
  rw [hrew, lintegral_boardLebesgue
    (hH.indicator ((measurableSet_cellInterval N i).prod (measurableSet_cellInterval N j)))]
  by_cases hN : 0 < N
  · have hcongr_x : ∀ x ∈ BoardInterval,
        (∫⁻ y in BoardInterval,
          (cellInterval N i ×ˢ cellInterval N j).indicator H (x, y) ∂volume) =
        (cellInterval N i).indicator
          (fun x => ∫⁻ y in cellInterval N j, H (x, y) ∂volume) x := by
      intro x _
      by_cases hx : x ∈ cellInterval N i
      · rw [indicator_of_mem hx]
        have hy_eq : (fun y : ℝ =>
            (cellInterval N i ×ˢ cellInterval N j).indicator H (x, y)) =
            (cellInterval N j).indicator (fun y => H (x, y)) := by
          ext y
          by_cases hy : y ∈ cellInterval N j
          · have hxy : (x, y) ∈ cellInterval N i ×ˢ cellInterval N j := ⟨hx, hy⟩
            rw [indicator_of_mem hxy, indicator_of_mem hy]
          · have hxy : (x, y) ∉ cellInterval N i ×ˢ cellInterval N j := fun h => hy h.2
            rw [indicator_of_notMem hxy, indicator_of_notMem hy]
        rw [hy_eq, lintegral_indicator (measurableSet_cellInterval N j),
          Measure.restrict_restrict (measurableSet_cellInterval N j),
          inter_eq_self_of_subset_left (cellInterval_subset_boardInterval hN j)]
      · rw [indicator_of_notMem hx]
        have hy0 : (fun y : ℝ =>
            (cellInterval N i ×ˢ cellInterval N j).indicator H (x, y)) = 0 := by
          ext y
          have hxy : (x, y) ∉ cellInterval N i ×ˢ cellInterval N j := fun h => hx h.1
          rw [indicator_of_notMem hxy]; rfl
        rw [hy0]; exact lintegral_zero
    rw [setLIntegral_congr_fun measurableSet_boardInterval (fun x hx => hcongr_x x hx),
      lintegral_indicator (measurableSet_cellInterval N i),
      Measure.restrict_restrict (measurableSet_cellInterval N i),
      inter_eq_self_of_subset_left (cellInterval_subset_boardInterval hN i)]
  · exact Fin.elim0 (Nat.eq_zero_of_not_pos hN ▸ i)

lemma boardLebesgue_gridCell {N : ℕ} (hN : 0 < N) (i j : Fin N) :
    boardLebesgue (gridCell N i j) = ENNReal.ofReal (1 / ((N : ℝ) ^ 2)) := by
  have h1 : boardLebesgue (gridCell N i j) =
      ∫⁻ p in gridCell N i j, (fun _ : ℝ × ℝ => (1 : ℝ≥0∞)) p.1 ∂boardLebesgue := by
    simp
  rw [h1, setLIntegral_gridCell i j measurable_const,
    lintegral_const, Measure.restrict_apply_univ, volume_cellInterval hN i,
    lintegral_const, Measure.restrict_apply_univ, volume_cellInterval hN j, one_mul,
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1; ring

lemma boardSquare_ae_gridCells {N : ℕ} (hN : 0 < N) :
    (⋃ i : Fin N, ⋃ j : Fin N, gridCell N i j) ∈ ae boardLebesgue := by
  let U : Set BoardSquare := ⋃ i : Fin N, ⋃ j : Fin N, gridCell N i j
  have hU_meas : MeasurableSet U :=
    MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun j => measurableSet_gridCell N i j
  have hdisj_outer : ∀ i₁ i₂ : Fin N, i₁ ≠ i₂ →
      Disjoint (⋃ j : Fin N, gridCell N i₁ j) (⋃ j : Fin N, gridCell N i₂ j) := by
    intro i₁ i₂ hii
    rw [Set.disjoint_left]
    intro p hp1 hp2
    rcases mem_iUnion.mp hp1 with ⟨j₁, hj1⟩
    rcases mem_iUnion.mp hp2 with ⟨j₂, hj2⟩
    exact Set.disjoint_left.mp (disjoint_cellInterval hN hii) hj1.1 hj2.1
  have hdisj_inner : ∀ (i : Fin N) (j₁ j₂ : Fin N), j₁ ≠ j₂ →
      Disjoint (gridCell N i j₁) (gridCell N i j₂) := by
    intro i j₁ j₂ hjj
    rw [Set.disjoint_left]
    intro p hp1 hp2
    exact Set.disjoint_left.mp (disjoint_cellInterval hN hjj) hp1.2 hp2.2
  have hU_vol : boardLebesgue U = 1 := by
    let rowCell : Fin N → Set BoardSquare :=
      fun i => ⋃ j ∈ (Finset.univ : Finset (Fin N)), gridCell N i j
    have h1 : U = ⋃ i ∈ (Finset.univ : Finset (Fin N)), rowCell i := by simp [U, rowCell]
    have hdisj_row : ∀ i₁ ∈ (Finset.univ : Finset (Fin N)),
        ∀ i₂ ∈ (Finset.univ : Finset (Fin N)), i₁ ≠ i₂ → Disjoint (rowCell i₁) (rowCell i₂) := by
      intro i₁ _ i₂ _ h
      simpa [rowCell] using hdisj_outer i₁ i₂ h
    have hmeas_row : ∀ i ∈ (Finset.univ : Finset (Fin N)), MeasurableSet (rowCell i) :=
      fun i _ => MeasurableSet.biUnion (Finset.countable_toSet _)
        (fun j _ => measurableSet_gridCell N i j)
    rw [h1, measure_biUnion_finset hdisj_row hmeas_row]
    have hin : ∀ i : Fin N, boardLebesgue (rowCell i) = ENNReal.ofReal (1 / (N : ℝ)) := by
      dsimp [rowCell]
      intro i
      rw [measure_biUnion_finset (fun j₁ _ j₂ _ h => hdisj_inner i j₁ j₂ h)
        (fun j _ => measurableSet_gridCell N i j)]
      simp_rw [boardLebesgue_gridCell hN i, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        ← ENNReal.ofReal_nsmul, nsmul_eq_mul]
      congr 1
      have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
      field_simp [hN_ne]
    simp_rw [hin, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      ← ENNReal.ofReal_nsmul, nsmul_eq_mul]
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    rw [mul_one_div_cancel hN_pos.ne', ENNReal.ofReal_one]
  have huniv : boardLebesgue univ = 1 := by
    have h1 : boardLebesgue univ =
        ∫⁻ p : BoardSquare, (fun _ : ℝ × ℝ => (1 : ℝ≥0∞)) p.1 ∂boardLebesgue := by simp
    rw [h1, lintegral_boardLebesgue (H := fun _ => (1 : ℝ≥0∞)) measurable_const,
      lintegral_const, Measure.restrict_apply_univ, volume_boardInterval, mul_one,
      lintegral_const, Measure.restrict_apply_univ, volume_boardInterval, mul_one]
  rw [mem_ae_iff]
  have hcompl : Uᶜ = univ \ U := (compl_eq_univ_sdiff U)
  rw [hcompl, measure_sdiff (subset_univ U) hU_meas.nullMeasurableSet
    (by rw [hU_vol]; exact ENNReal.one_ne_top), huniv, hU_vol, tsub_self]

noncomputable def cellAvgMatrix (N : ℕ) (d : ℝ × ℝ → ℝ≥0) (i j : Fin N) : ℝ≥0 :=
  ((N : ℝ≥0) ^ 2) * (∫⁻ p in gridCell N i j, (d p.1 : ℝ≥0∞) ∂boardLebesgue).toNNReal

lemma coe_cellAvgMatrix {N : ℕ} (d : ℝ × ℝ → ℝ≥0) (hd_meas : Measurable d)
    (hrow : ∀ x ∈ BoardInterval, ∫⁻ y in BoardInterval, (d (x, y) : ℝ≥0∞) ∂volume = 1)
    (i j : Fin N) :
    (cellAvgMatrix N d i j : ℝ≥0∞) =
      ENNReal.ofReal ((N : ℝ) ^ 2) *
        ∫⁻ p in gridCell N i j, (d p.1 : ℝ≥0∞) ∂boardLebesgue := by
  have htot : ∫⁻ p : BoardSquare, (d p.1 : ℝ≥0∞) ∂boardLebesgue = 1 := by
    rw [lintegral_boardLebesgue hd_meas.coe_nnreal_ennreal,
      setLIntegral_congr_fun measurableSet_boardInterval (fun x hx => hrow x hx),
      lintegral_const, Measure.restrict_apply_univ, volume_boardInterval, one_mul]
  have hlt : (∫⁻ p in gridCell N i j, (d p.1 : ℝ≥0∞) ∂boardLebesgue) < ⊤ := by
    refine (setLIntegral_le_lintegral _ _).trans_lt ?_
    rw [htot]; exact ENNReal.one_lt_top
  dsimp only [cellAvgMatrix]
  rw [ENNReal.coe_mul, ENNReal.coe_toNNReal hlt.ne]
  congr 1
  rw [← ENNReal.ofReal_coe_nnreal]
  push_cast; rfl

lemma cellAvgMatrix_row_sum {N : ℕ} (hN : 0 < N) (d : ℝ × ℝ → ℝ≥0) (hd_meas : Measurable d)
    (hrow : ∀ x ∈ BoardInterval, ∫⁻ y in BoardInterval, (d (x, y) : ℝ≥0∞) ∂volume = 1)
    (i : Fin N) :
    ∑ j : Fin N, cellAvgMatrix N d i j = (N : ℝ≥0) := by
  rw [← ENNReal.coe_inj, ENNReal.ofNNReal_finsetSum]
  simp_rw [coe_cellAvgMatrix d hd_meas hrow i, ← Finset.mul_sum,
    setLIntegral_gridCell _ _ hd_meas.coe_nnreal_ennreal]
  have hm_j : ∀ j : Fin N,
      Measurable fun x : ℝ => ∫⁻ y in cellInterval N j, (d (x, y) : ℝ≥0∞) ∂volume :=
    fun _ => Measurable.lintegral_prod_right' hd_meas.coe_nnreal_ennreal
  rw [← lintegral_finsetSum _ (fun j _ => hm_j j)]
  have hcongr : ∀ x ∈ cellInterval N i,
      (∑ j : Fin N, ∫⁻ y in cellInterval N j, (d (x, y) : ℝ≥0∞) ∂volume) = 1 := by
    intro x hx
    rw [← setLIntegral_boardInterval_eq_sum_cells hN]
    exact hrow x (cellInterval_subset_boardInterval hN i hx)
  rw [setLIntegral_congr_fun (measurableSet_cellInterval N i) (fun x hx => hcongr x hx),
    lintegral_const, Measure.restrict_apply_univ, volume_cellInterval hN i, one_mul,
    ← ENNReal.ofReal_mul (by positivity)]
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have halg : ((N : ℝ) ^ 2) * (1 / (N : ℝ)) = (N : ℝ) := by field_simp [hN_pos.ne']
  rw [halg, ← ENNReal.ofReal_coe_nnreal, NNReal.coe_natCast]

lemma cellAvgMatrix_col_sum {N : ℕ} (hN : 0 < N) (d : ℝ × ℝ → ℝ≥0) (hd_meas : Measurable d)
    (hrow : ∀ x ∈ BoardInterval, ∫⁻ y in BoardInterval, (d (x, y) : ℝ≥0∞) ∂volume = 1)
    (hcol : ∀ y ∈ BoardInterval, ∫⁻ x in BoardInterval, (d (x, y) : ℝ≥0∞) ∂volume = 1)
    (j : Fin N) :
    ∑ i : Fin N, cellAvgMatrix N d i j = (N : ℝ≥0) := by
  rw [← ENNReal.coe_inj, ENNReal.ofNNReal_finsetSum]
  simp_rw [coe_cellAvgMatrix d hd_meas hrow _ j, ← Finset.mul_sum,
    setLIntegral_gridCell _ j hd_meas.coe_nnreal_ennreal]
  have hswap : ∀ i : Fin N,
      (∫⁻ x in cellInterval N i, ∫⁻ y in cellInterval N j, (d (x, y) : ℝ≥0∞) ∂volume ∂volume) =
      ∫⁻ y in cellInterval N j, ∫⁻ x in cellInterval N i, (d (x, y) : ℝ≥0∞) ∂volume ∂volume :=
    fun _ => lintegral_lintegral_swap hd_meas.coe_nnreal_ennreal.aemeasurable
  simp_rw [hswap]
  have hm_i : ∀ i : Fin N,
      Measurable fun y : ℝ => ∫⁻ x in cellInterval N i, (d (x, y) : ℝ≥0∞) ∂volume := by
    intro i
    exact Measurable.lintegral_prod_right'
      (f := fun yx : ℝ × ℝ => (d (yx.2, yx.1) : ℝ≥0∞))
      (hd_meas.coe_nnreal_ennreal.comp (measurable_snd.prodMk measurable_fst))
  rw [← lintegral_finsetSum _ (fun i _ => hm_i i)]
  have hcongr : ∀ y ∈ cellInterval N j,
      (∑ i : Fin N, ∫⁻ x in cellInterval N i, (d (x, y) : ℝ≥0∞) ∂volume) = 1 := by
    intro y hy
    rw [← setLIntegral_boardInterval_eq_sum_cells hN]
    exact hcol y (cellInterval_subset_boardInterval hN j hy)
  rw [setLIntegral_congr_fun (measurableSet_cellInterval N j) (fun y hy => hcongr y hy),
    lintegral_const, Measure.restrict_apply_univ, volume_cellInterval hN j, one_mul,
    ← ENNReal.ofReal_mul (by positivity)]
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have halg : ((N : ℝ) ^ 2) * (1 / (N : ℝ)) = (N : ℝ) := by field_simp [hN_pos.ne']
  rw [halg, ← ENNReal.ofReal_coe_nnreal, NNReal.coe_natCast]

/-! ## Section 2: Mixed `3m`-Step Queenon Matrix and Closeness Estimates -/

private lemma refined_kappa_row_sum {m : ℕ} (hm : 0 < m) (i : Fin (3 * m)) :
    ∑ j : Fin (3 * m),
      kappaMatrix ⟨i.1 / m, Nat.div_lt_of_lt_mul (by linarith [i.2])⟩
        ⟨j.1 / m, Nat.div_lt_of_lt_mul (by linarith [j.2])⟩ =
      ((3 * m : ℕ) : ℝ≥0) := by
  let e : Fin 3 × Fin m ≃ Fin (3 * m) :=
    { toFun := fun qr => ⟨qr.1.1 * m + qr.2.1, by nlinarith [qr.1.2, qr.2.2]⟩
      invFun := fun j =>
        (⟨j.1 / m, Nat.div_lt_of_lt_mul (by linarith [j.2])⟩, ⟨j.1 % m, Nat.mod_lt j.1 hm⟩)
      left_inv := fun ⟨q, r⟩ => by
        have hdiv : (q.1 * m + r.1) / m = q.1 := by
          rw [Nat.add_comm, Nat.add_mul_div_right _ _ hm, Nat.div_eq_zero_iff.mpr (Or.inr r.2),
            Nat.zero_add]
        have hmod : (q.1 * m + r.1) % m = r.1 := by
          rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt r.2]
        ext <;> dsimp <;> [exact hdiv; exact hmod]
      right_inv := fun j => by
        ext; dsimp
        have h := Nat.div_add_mod j.1 m
        linarith }
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
  have hinner : ∀ q : Fin 3,
      (∑ r : Fin m,
        kappaMatrix ⟨i.1 / m, Nat.div_lt_of_lt_mul (by linarith [i.2])⟩
          ⟨(e (q, r)).1 / m, Nat.div_lt_of_lt_mul (by linarith [(e (q, r)).2])⟩) =
      (m : ℝ≥0) * kappaMatrix ⟨i.1 / m, Nat.div_lt_of_lt_mul (by linarith [i.2])⟩ q := by
    intro q
    have hq : ∀ r : Fin m,
        (⟨(e (q, r)).1 / m, Nat.div_lt_of_lt_mul (by linarith [(e (q, r)).2])⟩ : Fin 3) = q := by
      intro r; ext; dsimp [e]
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hm, Nat.div_eq_zero_iff.mpr (Or.inr r.2),
        Nat.zero_add]
    simp_rw [hq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  simp_rw [hinner, ← Finset.mul_sum, kappaMatrix_row_sum]
  push_cast; ring

private lemma refined_kappa_col_sum {m : ℕ} (hm : 0 < m) (j : Fin (3 * m)) :
    ∑ i : Fin (3 * m),
      kappaMatrix ⟨i.1 / m, Nat.div_lt_of_lt_mul (by linarith [i.2])⟩
        ⟨j.1 / m, Nat.div_lt_of_lt_mul (by linarith [j.2])⟩ =
      ((3 * m : ℕ) : ℝ≥0) := by
  let e : Fin 3 × Fin m ≃ Fin (3 * m) :=
    { toFun := fun qr => ⟨qr.1.1 * m + qr.2.1, by nlinarith [qr.1.2, qr.2.2]⟩
      invFun := fun i =>
        (⟨i.1 / m, Nat.div_lt_of_lt_mul (by linarith [i.2])⟩, ⟨i.1 % m, Nat.mod_lt i.1 hm⟩)
      left_inv := fun ⟨q, r⟩ => by
        have hdiv : (q.1 * m + r.1) / m = q.1 := by
          rw [Nat.add_comm, Nat.add_mul_div_right _ _ hm, Nat.div_eq_zero_iff.mpr (Or.inr r.2),
            Nat.zero_add]
        have hmod : (q.1 * m + r.1) % m = r.1 := by
          rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt r.2]
        ext <;> dsimp <;> [exact hdiv; exact hmod]
      right_inv := fun i => by
        ext; dsimp
        have h := Nat.div_add_mod i.1 m
        linarith }
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
  have hinner : ∀ q : Fin 3,
      (∑ r : Fin m,
        kappaMatrix ⟨(e (q, r)).1 / m, Nat.div_lt_of_lt_mul (by linarith [(e (q, r)).2])⟩
          ⟨j.1 / m, Nat.div_lt_of_lt_mul (by linarith [j.2])⟩) =
      (m : ℝ≥0) * kappaMatrix q ⟨j.1 / m, Nat.div_lt_of_lt_mul (by linarith [j.2])⟩ := by
    intro q
    have hq : ∀ r : Fin m,
        (⟨(e (q, r)).1 / m, Nat.div_lt_of_lt_mul (by linarith [(e (q, r)).2])⟩ : Fin 3) = q := by
      intro r; ext; dsimp [e]
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hm, Nat.div_eq_zero_iff.mpr (Or.inr r.2),
        Nat.zero_add]
    simp_rw [hq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  simp_rw [hinner, ← Finset.mul_sum, kappaMatrix_col_sum]
  push_cast; ring

private lemma coe_real_toNNReal_ennreal {t : ℝ} (ht : 0 ≤ t) :
    (Real.toNNReal t : ℝ≥0∞) = ENNReal.ofReal t := by
  rw [← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal t ht]

noncomputable def mixedDensity (μ : ProbabilityMeasure BoardSquare) (ε : ℝ) (z : ℝ × ℝ) : ℝ≥0 :=
  Real.toNNReal (1 - 6 * ε) * gDensity μ ε z + Real.toNNReal (6 * ε) * kappaDensity z

noncomputable def mixedMatrix (μ : ProbabilityMeasure BoardSquare) (ε : ℝ) (m : ℕ)
    (i j : Fin (3 * m)) : ℝ≥0 :=
  Real.toNNReal (1 - 6 * ε) * cellAvgMatrix (3 * m) (gDensity μ ε) i j +
    Real.toNNReal (6 * ε) *
      kappaMatrix ⟨i.1 / m, Nat.div_lt_of_lt_mul (by linarith [i.2])⟩
        ⟨j.1 / m, Nat.div_lt_of_lt_mul (by linarith [j.2])⟩

lemma mixedMatrix_row_sum {μ : ProbabilityMeasure BoardSquare} (hperm : IsPermuton μ)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 100) {m : ℕ} (hm : 0 < m) (i : Fin (3 * m)) :
    ∑ j : Fin (3 * m), mixedMatrix μ ε m i j = ((3 * m : ℕ) : ℝ≥0) := by
  dsimp [mixedMatrix]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    cellAvgMatrix_row_sum (by omega) (gDensity μ ε) (measurable_gDensity hperm hε0 hε1)
      (fun x hx => gDensity_row_integral hperm hε0 hε1 hx) i,
    refined_kappa_row_sum hm i, ← add_mul]
  have hw : Real.toNNReal (1 - 6 * ε) + Real.toNNReal (6 * ε) = 1 := by
    ext
    push_cast
    rw [Real.coe_toNNReal _ (by linarith), Real.coe_toNNReal _ (by linarith)]
    ring
  rw [hw, one_mul]

lemma mixedMatrix_col_sum {μ : ProbabilityMeasure BoardSquare} (hperm : IsPermuton μ)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 100) {m : ℕ} (hm : 0 < m) (j : Fin (3 * m)) :
    ∑ i : Fin (3 * m), mixedMatrix μ ε m i j = ((3 * m : ℕ) : ℝ≥0) := by
  dsimp [mixedMatrix]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    cellAvgMatrix_col_sum (by omega) (gDensity μ ε) (measurable_gDensity hperm hε0 hε1)
      (fun x hx => gDensity_row_integral hperm hε0 hε1 hx)
      (fun y hy => gDensity_col_integral hperm hε0 hε1 hy) j,
    refined_kappa_col_sum hm j, ← add_mul]
  have hw : Real.toNNReal (1 - 6 * ε) + Real.toNNReal (6 * ε) = 1 := by
    ext
    push_cast
    rw [Real.coe_toNNReal _ (by linarith), Real.coe_toNNReal _ (by linarith)]
    ring
  rw [hw, one_mul]

lemma stepDensity_mixed_ae_close {μ : ProbabilityMeasure BoardSquare} (hperm : IsPermuton μ)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 100) {m : ℕ} (hm : 0 < m) :
    let δ : ℝ := 6 / ((ε ^ 2) * ((3 * m : ℕ) : ℝ))
    ∀ᵐ p ∂boardLebesgue,
      (stepDensity (3 * m) (mixedMatrix μ ε m) p.1 : ℝ≥0∞) ≤
        (mixedDensity μ ε p.1 : ℝ≥0∞) + ENNReal.ofReal δ ∧
      (mixedDensity μ ε p.1 : ℝ≥0∞) ≤
        (stepDensity (3 * m) (mixedMatrix μ ε m) p.1 : ℝ≥0∞) + ENNReal.ofReal δ := by
  intro δ
  have h3m : 0 < 3 * m := by omega
  have h3m_pos : (0 : ℝ) < ((3 * m : ℕ) : ℝ) := Nat.cast_pos.mpr h3m
  have hδ_nn : 0 ≤ δ := by dsimp [δ]; positivity
  filter_upwards [boardSquare_ae_gridCells h3m] with p hp
  rcases mem_iUnion.mp hp with ⟨i, hp1⟩
  rcases mem_iUnion.mp hp1 with ⟨j, hpij⟩
  have hp_cell : p.1 ∈ cellInterval (3 * m) i ×ˢ cellInterval (3 * m) j := hpij
  rw [stepDensity_eq_on_cell h3m (mixedMatrix μ ε m) i j hp_cell]
  have hk_eq := kappaDensity_eq_on_refined_cell hm i j hp_cell
  have hcell_sub : ∀ q ∈ gridCell (3 * m) i j,
      |q.1.1 - p.1.1| + |q.1.2 - p.1.2| ≤ 2 / ((3 * m : ℕ) : ℝ) := by
    intro q hq
    rcases hq with ⟨⟨hqx1, hqx2⟩, ⟨hqy1, hqy2⟩⟩
    rcases hpij with ⟨⟨hpx1, hpx2⟩, ⟨hpy1, hpy2⟩⟩
    have hx : |q.1.1 - p.1.1| ≤ 1 / ((3 * m : ℕ) : ℝ) := by
      rw [abs_le]
      have hlen : (((i : ℝ) + 1) / ((3 * m : ℕ) : ℝ) - 1 / 2) -
          ((i : ℝ) / ((3 * m : ℕ) : ℝ) - 1 / 2) = 1 / ((3 * m : ℕ) : ℝ) := by
        field_simp [h3m_pos.ne']; ring
      exact ⟨by linarith, by linarith⟩
    have hy : |q.1.2 - p.1.2| ≤ 1 / ((3 * m : ℕ) : ℝ) := by
      rw [abs_le]
      have hlen : (((j : ℝ) + 1) / ((3 * m : ℕ) : ℝ) - 1 / 2) -
          ((j : ℝ) / ((3 * m : ℕ) : ℝ) - 1 / 2) = 1 / ((3 * m : ℕ) : ℝ) := by
        field_simp [h3m_pos.ne']; ring
      exact ⟨by linarith, by linarith⟩
    calc
      |q.1.1 - p.1.1| + |q.1.2 - p.1.2|
          ≤ 1 / ((3 * m : ℕ) : ℝ) + 1 / ((3 * m : ℕ) : ℝ) := add_le_add hx hy
      _ = 2 / ((3 * m : ℕ) : ℝ) := by ring
  have hg_cell : ∀ q ∈ gridCell (3 * m) i j,
      (gDensity μ ε q.1 : ℝ≥0∞) ≤ (gDensity μ ε p.1 : ℝ≥0∞) + ENNReal.ofReal δ ∧
      (gDensity μ ε p.1 : ℝ≥0∞) ≤ (gDensity μ ε q.1 : ℝ≥0∞) + ENNReal.ofReal δ := by
    intro q hq
    have hlip := abs_gVal_sub_le hperm hε0 hε1 q.2 p.2
    have hdist := hcell_sub q hq
    have hbound : |gVal μ ε q.1 - gVal μ ε p.1| ≤ δ := by
      calc
        |gVal μ ε q.1 - gVal μ ε p.1|
            ≤ (3 / (ε ^ 2)) * (|q.1.1 - p.1.1| + |q.1.2 - p.1.2|) := hlip
        _ ≤ (3 / (ε ^ 2)) * (2 / ((3 * m : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_left hdist (by positivity)
        _ = δ := by dsimp [δ]; ring
    rw [abs_le] at hbound
    rw [ennreal_gDensity μ hε0 hε1 q.1, ennreal_gDensity μ hε0 hε1 p.1,
      ← ENNReal.ofReal_add (gVal_nonneg μ hε0 hε1 p.1) hδ_nn,
      ← ENNReal.ofReal_add (gVal_nonneg μ hε0 hε1 q.1) hδ_nn]
    exact ⟨ENNReal.ofReal_le_ofReal (by linarith), ENNReal.ofReal_le_ofReal (by linarith)⟩
  have hG_up : (cellAvgMatrix (3 * m) (gDensity μ ε) i j : ℝ≥0∞) ≤
      (gDensity μ ε p.1 : ℝ≥0∞) + ENNReal.ofReal δ := by
    rw [coe_cellAvgMatrix (gDensity μ ε) (measurable_gDensity hperm hε0 hε1)
      (fun x hx => gDensity_row_integral hperm hε0 hε1 hx) i j]
    calc
      ENNReal.ofReal (((3 * m : ℕ) : ℝ) ^ 2) *
          (∫⁻ q in gridCell (3 * m) i j, (gDensity μ ε q.1 : ℝ≥0∞) ∂boardLebesgue)
          ≤ ENNReal.ofReal (((3 * m : ℕ) : ℝ) ^ 2) *
              (∫⁻ _ in gridCell (3 * m) i j,
                ((gDensity μ ε p.1 : ℝ≥0∞) + ENNReal.ofReal δ) ∂boardLebesgue) :=
            mul_le_mul' le_rfl
              (setLIntegral_mono' (measurableSet_gridCell (3 * m) i j) fun q hq => (hg_cell q hq).1)
      _ = ENNReal.ofReal (((3 * m : ℕ) : ℝ) ^ 2) *
            (((gDensity μ ε p.1 : ℝ≥0∞) + ENNReal.ofReal δ) *
              ENNReal.ofReal (1 / (((3 * m : ℕ) : ℝ) ^ 2))) := by
            rw [lintegral_const, Measure.restrict_apply_univ, boardLebesgue_gridCell h3m i j]
      _ = (gDensity μ ε p.1 : ℝ≥0∞) + ENNReal.ofReal δ := by
            rw [← mul_assoc, mul_comm (ENNReal.ofReal (((3 * m : ℕ) : ℝ) ^ 2)),
              mul_assoc, ← ENNReal.ofReal_mul (by positivity),
              mul_one_div_cancel (by positivity), ENNReal.ofReal_one, mul_one]
  have hG_lo : (gDensity μ ε p.1 : ℝ≥0∞) ≤
      (cellAvgMatrix (3 * m) (gDensity μ ε) i j : ℝ≥0∞) + ENNReal.ofReal δ := by
    rw [coe_cellAvgMatrix (gDensity μ ε) (measurable_gDensity hperm hε0 hε1)
      (fun x hx => gDensity_row_integral hperm hε0 hε1 hx) i j]
    have hm_gd : Measurable (fun q : BoardSquare => (gDensity μ ε q.1 : ℝ≥0∞)) :=
      (measurable_gDensity hperm hε0 hε1).coe_nnreal_ennreal.comp measurable_subtype_coe
    calc
      (gDensity μ ε p.1 : ℝ≥0∞)
          = ENNReal.ofReal (((3 * m : ℕ) : ℝ) ^ 2) *
              (∫⁻ _ in gridCell (3 * m) i j, (gDensity μ ε p.1 : ℝ≥0∞) ∂boardLebesgue) := by
            rw [lintegral_const, Measure.restrict_apply_univ, boardLebesgue_gridCell h3m i j,
              ← mul_assoc, mul_comm (ENNReal.ofReal (((3 * m : ℕ) : ℝ) ^ 2)),
              mul_assoc, ← ENNReal.ofReal_mul (by positivity),
              mul_one_div_cancel (by positivity), ENNReal.ofReal_one, mul_one]
      _ ≤ ENNReal.ofReal (((3 * m : ℕ) : ℝ) ^ 2) *
            (∫⁻ q in gridCell (3 * m) i j,
              ((gDensity μ ε q.1 : ℝ≥0∞) + ENNReal.ofReal δ) ∂boardLebesgue) :=
            mul_le_mul' le_rfl
              (setLIntegral_mono' (measurableSet_gridCell (3 * m) i j) fun q hq => (hg_cell q hq).2)
      _ = ENNReal.ofReal (((3 * m : ℕ) : ℝ) ^ 2) *
            (∫⁻ q in gridCell (3 * m) i j, (gDensity μ ε q.1 : ℝ≥0∞) ∂boardLebesgue) +
          ENNReal.ofReal δ := by
            rw [lintegral_add_right _ measurable_const, lintegral_const,
              Measure.restrict_apply_univ, boardLebesgue_gridCell h3m i j, mul_add,
              ← mul_assoc _ (ENNReal.ofReal δ),
              mul_comm (ENNReal.ofReal (((3 * m : ℕ) : ℝ) ^ 2)) (ENNReal.ofReal δ),
              mul_assoc (ENNReal.ofReal δ), ← ENNReal.ofReal_mul (by positivity),
              mul_one_div_cancel (by positivity), ENNReal.ofReal_one, mul_one]
  have hw_le1 : (Real.toNNReal (1 - 6 * ε) : ℝ≥0∞) ≤ 1 := by
    rw [← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal _ (by linarith), ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  dsimp only [mixedMatrix, mixedDensity]
  rw [ENNReal.coe_add, ENNReal.coe_add, ENNReal.coe_mul, ENNReal.coe_mul,
    ENNReal.coe_mul, ENNReal.coe_mul, hk_eq]
  set w1 : ℝ≥0∞ := (Real.toNNReal (1 - 6 * ε) : ℝ≥0∞)
  set Kterm : ℝ≥0∞ := (Real.toNNReal (6 * ε) : ℝ≥0∞) *
    (kappaMatrix ⟨i.1 / m, Nat.div_lt_of_lt_mul (by linarith [i.2])⟩
      ⟨j.1 / m, Nat.div_lt_of_lt_mul (by linarith [j.2])⟩ : ℝ≥0∞)
  constructor
  · calc
      w1 * (cellAvgMatrix (3 * m) (gDensity μ ε) i j : ℝ≥0∞) + Kterm
          ≤ w1 * ((gDensity μ ε p.1 : ℝ≥0∞) + ENNReal.ofReal δ) + Kterm :=
            add_le_add (mul_le_mul' le_rfl hG_up) le_rfl
      _ = (w1 * (gDensity μ ε p.1 : ℝ≥0∞) + Kterm) + w1 * ENNReal.ofReal δ := by ring
      _ ≤ (w1 * (gDensity μ ε p.1 : ℝ≥0∞) + Kterm) + 1 * ENNReal.ofReal δ :=
            add_le_add le_rfl (mul_le_mul' hw_le1 le_rfl)
      _ = (w1 * (gDensity μ ε p.1 : ℝ≥0∞) + Kterm) + ENNReal.ofReal δ := by rw [one_mul]
  · calc
      w1 * (gDensity μ ε p.1 : ℝ≥0∞) + Kterm
          ≤ w1 * ((cellAvgMatrix (3 * m) (gDensity μ ε) i j : ℝ≥0∞) + ENNReal.ofReal δ) + Kterm :=
            add_le_add (mul_le_mul' le_rfl hG_lo) le_rfl
      _ = (w1 * (cellAvgMatrix (3 * m) (gDensity μ ε) i j : ℝ≥0∞) + Kterm) +
            w1 * ENNReal.ofReal δ := by ring
      _ ≤ (w1 * (cellAvgMatrix (3 * m) (gDensity μ ε) i j : ℝ≥0∞) + Kterm) +
            1 * ENNReal.ofReal δ :=
            add_le_add le_rfl (mul_le_mul' hw_le1 le_rfl)
      _ = (w1 * (cellAvgMatrix (3 * m) (gDensity μ ε) i j : ℝ≥0∞) + Kterm) +
            ENNReal.ofReal δ := by rw [one_mul]

/-! ## Section 3: Explicit Approximating Sequence in `StepQueenons` and Weak Convergence -/

noncomputable def gridScale (ε : ℝ) : ℕ :=
  Nat.ceil (20 / (ε ^ 3)) + 1

lemma gridScale_pos (ε : ℝ) : 0 < gridScale ε :=
  Nat.succ_pos _

lemma gridScale_err_le {ε : ℝ} (hε0 : 0 < ε) :
    6 / ((ε ^ 2) * ((3 * gridScale ε : ℕ) : ℝ)) ≤ ε / 10 := by
  have hm_ge : 20 / (ε ^ 3) ≤ (gridScale ε : ℝ) := by
    dsimp [gridScale]
    have h1 : 20 / (ε ^ 3) ≤ (Nat.ceil (20 / (ε ^ 3)) : ℝ) := Nat.le_ceil _
    push_cast; linarith
  have h3m_ge : 60 / (ε ^ 3) ≤ ((3 * gridScale ε : ℕ) : ℝ) := by
    calc
      60 / (ε ^ 3) = 3 * (20 / (ε ^ 3)) := by ring
      _ ≤ 3 * (gridScale ε : ℝ) := by linarith
      _ = ((3 * gridScale ε : ℕ) : ℝ) := by push_cast; ring
  have h3m_pos : (0 : ℝ) < ((3 * gridScale ε : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (by have := gridScale_pos ε; omega)
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  have hmul : (60 / (ε ^ 3)) * (ε ^ 3) ≤ ((3 * gridScale ε : ℕ) : ℝ) * (ε ^ 3) :=
    mul_le_mul_of_nonneg_right h3m_ge (by positivity)
  have h60 : (60 / (ε ^ 3)) * (ε ^ 3) = 60 := div_mul_cancel₀ 60 (by positivity)
  rw [h60] at hmul
  nlinarith

noncomputable def approxStepQueenon {μ : ProbabilityMeasure BoardSquare} (hperm : IsPermuton μ)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 100) : ProbabilityMeasure BoardSquare :=
  densityToProb
    (stepDensity (3 * gridScale ε) (mixedMatrix μ ε (gridScale ε)))
    (measurable_stepDensity (3 * gridScale ε) (mixedMatrix μ ε (gridScale ε)))
    (stepDensity_row_ae (by have := gridScale_pos ε; omega) (mixedMatrix μ ε (gridScale ε))
      (mixedMatrix_row_sum hperm hε0 hε1 (gridScale_pos ε)))

lemma approxStepQueenon_mem_stepQueenons {μ : ProbabilityMeasure BoardSquare}
    (hperm : IsPermuton μ) (hdiag : HasSubUniformDiagonals μ)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 100) :
    approxStepQueenon hperm hε0 hε1 ∈ StepQueenons := by
  refine ⟨⟨3 * gridScale ε, isNStepPermuton_stepDensity
    (by have := gridScale_pos ε; omega) (mixedMatrix μ ε (gridScale ε))
    (mixedMatrix_row_sum hperm hε0 hε1 (gridScale_pos ε))
    (mixedMatrix_col_sum hperm hε0 hε1 (gridScale_pos ε))⟩, ?_⟩
  intro a b _ hab _
  have hba : 0 ≤ b - a := sub_nonneg.mpr hab
  have herr_le : ENNReal.ofReal (6 / ((ε ^ 2) * ((3 * gridScale ε : ℕ) : ℝ))) ≤
      ENNReal.ofReal (ε / 10) :=
    ENNReal.ofReal_le_ofReal (gridScale_err_le hε0)
  have hae := stepDensity_mixed_ae_close hperm hε0 hε1 (gridScale_pos ε)
  have hdiag_bound : ∀ (S : Set BoardSquare), MeasurableSet S →
      boardLebesgue S ≤ ENNReal.ofReal (b - a) →
      (∫⁻ p : BoardSquare, S.indicator (fun q => (gDensity μ ε q.1 : ℝ≥0∞)) p ∂boardLebesgue) ≤
        ENNReal.ofReal ((1 + ε) * (b - a)) →
      (∫⁻ p : BoardSquare, S.indicator (fun q => (kappaDensity q.1 : ℝ≥0∞)) p ∂boardLebesgue) ≤
        ENNReal.ofReal ((4 / 5 : ℝ) * (b - a)) →
      (approxStepQueenon hperm hε0 hε1 : Measure BoardSquare) S ≤ ENNReal.ofReal (b - a) := by
    intro S hS_meas hS_vol hS_g hS_k
    change boardLebesgue.withDensity
        (fun p => (stepDensity (3 * gridScale ε) (mixedMatrix μ ε (gridScale ε)) p.1 : ℝ≥0∞)) S ≤ _
    rw [withDensity_apply _ hS_meas, ← lintegral_indicator hS_meas]
    have hae_S : ∀ᵐ p ∂boardLebesgue,
        S.indicator
          (fun q => (stepDensity (3 * gridScale ε) (mixedMatrix μ ε (gridScale ε)) q.1 : ℝ≥0∞)) p ≤
        (ENNReal.ofReal (1 - 6 * ε) *
          S.indicator (fun q => (gDensity μ ε q.1 : ℝ≥0∞)) p +
         ENNReal.ofReal (6 * ε) *
          S.indicator (fun q => (kappaDensity q.1 : ℝ≥0∞)) p) +
        S.indicator (fun _ => ENNReal.ofReal (ε / 10)) p := by
      filter_upwards [hae] with p hp
      by_cases hpS : p ∈ S
      · rw [indicator_of_mem hpS, indicator_of_mem hpS, indicator_of_mem hpS, indicator_of_mem hpS]
        have h1 := hp.1.trans (add_le_add le_rfl herr_le)
        dsimp only [mixedDensity] at h1
        rw [ENNReal.coe_add, ENNReal.coe_mul, ENNReal.coe_mul,
          coe_real_toNNReal_ennreal (by linarith),
          coe_real_toNNReal_ennreal (by linarith)] at h1
        exact h1
      · simp [indicator_of_notMem hpS]
    have hmgS : Measurable (fun p : BoardSquare =>
        S.indicator (fun q => (gDensity μ ε q.1 : ℝ≥0∞)) p) :=
      ((measurable_gDensity hperm hε0 hε1).coe_nnreal_ennreal.comp measurable_subtype_coe).indicator
        hS_meas
    have hmkS : Measurable (fun p : BoardSquare =>
        S.indicator (fun q => (kappaDensity q.1 : ℝ≥0∞)) p) :=
      ((measurable_stepDensity 3 kappaMatrix).coe_nnreal_ennreal.comp
        measurable_subtype_coe).indicator hS_meas
    have hm1 : Measurable (fun p : BoardSquare =>
        ENNReal.ofReal (1 - 6 * ε) * S.indicator (fun q => (gDensity μ ε q.1 : ℝ≥0∞)) p) :=
      hmgS.const_mul _
    have hm2 : Measurable (fun p : BoardSquare =>
        ENNReal.ofReal (6 * ε) * S.indicator (fun q => (kappaDensity q.1 : ℝ≥0∞)) p) :=
      hmkS.const_mul _
    calc
      (∫⁻ p : BoardSquare,
          S.indicator
            (fun q => (stepDensity (3 * gridScale ε) (mixedMatrix μ ε (gridScale ε)) q.1 : ℝ≥0∞)) p
          ∂boardLebesgue)
          ≤ ∫⁻ p : BoardSquare,
              ((ENNReal.ofReal (1 - 6 * ε) *
                  S.indicator (fun q => (gDensity μ ε q.1 : ℝ≥0∞)) p +
                ENNReal.ofReal (6 * ε) *
                  S.indicator (fun q => (kappaDensity q.1 : ℝ≥0∞)) p) +
               S.indicator (fun _ => ENNReal.ofReal (ε / 10)) p) ∂boardLebesgue :=
            lintegral_mono_ae hae_S
      _ = ENNReal.ofReal (1 - 6 * ε) *
            (∫⁻ p : BoardSquare, S.indicator (fun q => (gDensity μ ε q.1 : ℝ≥0∞)) p ∂boardLebesgue) +
          ENNReal.ofReal (6 * ε) *
            (∫⁻ p : BoardSquare, S.indicator (fun q => (kappaDensity q.1 : ℝ≥0∞)) p ∂boardLebesgue) +
          ENNReal.ofReal (ε / 10) * boardLebesgue S := by
            have hm12 : Measurable (fun p : BoardSquare =>
                ENNReal.ofReal (1 - 6 * ε) * S.indicator (fun q => (gDensity μ ε q.1 : ℝ≥0∞)) p +
                  ENNReal.ofReal (6 * ε) * S.indicator (fun q => (kappaDensity q.1 : ℝ≥0∞)) p) :=
              hm1.add hm2
            rw [lintegral_add_left hm12, lintegral_add_left hm1,
              lintegral_const_mul _ hmgS,
              lintegral_const_mul _ hmkS,
              lintegral_indicator (f := fun _ : BoardSquare => ENNReal.ofReal (ε / 10)) hS_meas, lintegral_const, Measure.restrict_apply_univ]
      _ ≤ ENNReal.ofReal (1 - 6 * ε) * ENNReal.ofReal ((1 + ε) * (b - a)) +
          ENNReal.ofReal (6 * ε) * ENNReal.ofReal ((4 / 5 : ℝ) * (b - a)) +
          ENNReal.ofReal (ε / 10) * ENNReal.ofReal (b - a) :=
            add_le_add
              (add_le_add (mul_le_mul' le_rfl hS_g) (mul_le_mul' le_rfl hS_k))
              (mul_le_mul' le_rfl hS_vol)
      _ = ENNReal.ofReal
            (((1 - 6 * ε) * (1 + ε) + (6 * ε) * (4 / 5) + (ε / 10)) * (b - a)) := by
            have hnn1 : 0 ≤ (1 - 6 * ε) * ((1 + ε) * (b - a)) :=
              mul_nonneg (by linarith) (mul_nonneg (by linarith) hba)
            have hnn2 : 0 ≤ (6 * ε) * ((4 / 5 : ℝ) * (b - a)) := by positivity
            have hnn3 : 0 ≤ (ε / 10) * (b - a) := by positivity
            rw [← ENNReal.ofReal_mul (by linarith), ← ENNReal.ofReal_mul (by positivity),
              ← ENNReal.ofReal_mul (by positivity),
              ← ENNReal.ofReal_add hnn1 hnn2,
              ← ENNReal.ofReal_add (add_nonneg hnn1 hnn2) hnn3]
            congr 1; ring
      _ ≤ ENNReal.ofReal (b - a) := by
            refine ENNReal.ofReal_le_ofReal ?_
            exact mul_le_of_le_one_left hba (by nlinarith)
  constructor
  · have hSm : {p : BoardSquare | a ≤ p.1.2 - p.1.1 ∧ p.1.2 - p.1.1 ≤ b} =
        {p : BoardSquare | a ≤ (-1 : ℝ) * p.1.1 + p.1.2 ∧ (-1 : ℝ) * p.1.1 + p.1.2 ≤ b} := by
      ext p; simp only [mem_ofPred_eq]; constructor <;> intro h <;> constructor <;> linarith
    have hmeas : MeasurableSet {p : BoardSquare | a ≤ p.1.2 - p.1.1 ∧ p.1.2 - p.1.1 ≤ b} :=
      ((isClosed_le continuous_const
        ((continuous_snd.comp continuous_subtype_val).sub
          (continuous_fst.comp continuous_subtype_val))).inter
       (isClosed_le
        ((continuous_snd.comp continuous_subtype_val).sub
          (continuous_fst.comp continuous_subtype_val)) continuous_const)).measurableSet
    refine hdiag_bound _ hmeas ?_ ?_ (kappaDensity_minus_strip_le a b)
    · rw [hSm]; exact boardLebesgue_diag_strip_le (-1) (Or.inr rfl) a b
    · rw [hSm]; exact gDensity_diag_strip_le hdiag hε0 hε1 (-1) (Or.inr rfl) hab
  · have hSp : {p : BoardSquare | a ≤ p.1.1 + p.1.2 ∧ p.1.1 + p.1.2 ≤ b} =
        {p : BoardSquare | a ≤ (1 : ℝ) * p.1.1 + p.1.2 ∧ (1 : ℝ) * p.1.1 + p.1.2 ≤ b} := by
      ext p; simp only [mem_ofPred_eq, one_mul]
    have hmeas : MeasurableSet {p : BoardSquare | a ≤ p.1.1 + p.1.2 ∧ p.1.1 + p.1.2 ≤ b} :=
      ((isClosed_le continuous_const
        ((continuous_fst.comp continuous_subtype_val).add
          (continuous_snd.comp continuous_subtype_val))).inter
       (isClosed_le
        ((continuous_fst.comp continuous_subtype_val).add
          (continuous_snd.comp continuous_subtype_val)) continuous_const)).measurableSet
    refine hdiag_bound _ hmeas ?_ ?_ (kappaDensity_plus_strip_le a b)
    · rw [hSp]; exact boardLebesgue_diag_strip_le 1 (Or.inl rfl) a b
    · rw [hSp]; exact gDensity_diag_strip_le hdiag hε0 hε1 1 (Or.inl rfl) hab

private noncomputable def epsSeq (n : ℕ) : ℝ :=
  1 / ((n : ℝ) + 100)

private lemma epsSeq_pos (n : ℕ) : 0 < epsSeq n := by
  dsimp [epsSeq]; positivity

private lemma epsSeq_le (n : ℕ) : epsSeq n ≤ 1 / 100 := by
  dsimp [epsSeq]
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  have : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  linarith

theorem subUniformPermutons_subset_queenons : SubUniformPermutons ⊆ Queenons := by
  rintro μ ⟨hperm, hdiag⟩
  let γ : ℕ → ProbabilityMeasure BoardSquare :=
    fun n => approxStepQueenon hperm (epsSeq_pos n) (epsSeq_le n)
  have hγ_mem : ∀ n : ℕ, γ n ∈ StepQueenons :=
    fun n => approxStepQueenon_mem_stepQueenons hperm hdiag (epsSeq_pos n) (epsSeq_le n)
  suffices hlim : Tendsto γ atTop (𝓝 μ) from
    mem_closure_of_tendsto hlim (Eventually.of_forall hγ_mem)
  rw [ProbabilityMeasure.tendsto_iff_forall_lintegral_tendsto]
  intro f
  have : CompactSpace BoardSquare :=
    isCompact_iff_compactSpace.mp (isCompact_Icc.prod isCompact_Icc)
  obtain ⟨M, hM_range⟩ := (isCompact_range f.continuous).bddAbove
  have hM : ∀ p : BoardSquare, f p ≤ M := fun p => hM_range ⟨p, rfl⟩
  let I : ℝ≥0∞ := ∫⁻ q : BoardSquare, (f q : ℝ≥0∞) ∂(μ : Measure BoardSquare)
  let u : ℕ → ℝ≥0∞ := fun n => ∫⁻ p : BoardSquare, (f p : ℝ≥0∞) ∂(γ n : Measure BoardSquare)
  have hI_fin : I ≤ (M : ℝ≥0∞) := by
    calc
      I ≤ ∫⁻ _ : BoardSquare, (M : ℝ≥0∞) ∂(μ : Measure BoardSquare) :=
          lintegral_mono fun q => ENNReal.coe_le_coe.mpr (hM q)
      _ = (M : ℝ≥0∞) := by rw [lintegral_const, measure_univ, mul_one]
  have hu_fin : ∀ n : ℕ, u n ≤ (M : ℝ≥0∞) := by
    intro n
    calc
      u n ≤ ∫⁻ _ : BoardSquare, (M : ℝ≥0∞) ∂(γ n : Measure BoardSquare) :=
            lintegral_mono fun p => ENNReal.coe_le_coe.mpr (hM p)
      _ = (M : ℝ≥0∞) := by rw [lintegral_const, measure_univ, mul_one]
  have hI_ne_top : I ≠ ⊤ := (hI_fin.trans_lt ENNReal.coe_lt_top).ne
  have hu_ne_top : ∀ n : ℕ, u n ≠ ⊤ := fun n => ((hu_fin n).trans_lt ENNReal.coe_lt_top).ne
  have hf_meas : Measurable (fun p : BoardSquare => (f p : ℝ≥0∞)) :=
    (ENNReal.continuous_coe.comp f.continuous).measurable
  have huniv_leb : boardLebesgue univ = 1 := by
    have h1 : boardLebesgue univ =
        ∫⁻ p : BoardSquare, (fun _ : ℝ × ℝ => (1 : ℝ≥0∞)) p.1 ∂boardLebesgue := by simp
    rw [h1, lintegral_boardLebesgue (H := fun _ => (1 : ℝ≥0∞)) measurable_const,
      lintegral_const, Measure.restrict_apply_univ, volume_boardInterval, mul_one,
      lintegral_const, Measure.restrict_apply_univ, volume_boardInterval, mul_one]
  have hkappa_mass : ∫⁻ p : BoardSquare, (kappaDensity p.1 : ℝ≥0∞) ∂boardLebesgue = 1 := by
    rw [lintegral_boardLebesgue (measurable_stepDensity 3 kappaMatrix).coe_nnreal_ennreal,
      lintegral_congr_ae (stepDensity_row_ae (by norm_num) kappaMatrix kappaMatrix_row_sum),
      lintegral_const, Measure.restrict_apply_univ, volume_boardInterval, one_mul]
  have hstep_est : ∀ (n : ℕ) (δ : ℝ),
      (∀ p q : BoardSquare, dist p q ≤ epsSeq n →
        ((f p : ℝ≥0∞) ≤ (f q : ℝ≥0∞) + ENNReal.ofReal δ ∧
         (f q : ℝ≥0∞) ≤ (f p : ℝ≥0∞) + ENNReal.ofReal δ)) →
      u n ≤ I + ENNReal.ofReal δ + ENNReal.ofReal (13 * epsSeq n) * (M : ℝ≥0∞) ∧
      I ≤ u n + ENNReal.ofReal δ + ENNReal.ofReal (13 * epsSeq n) * (M : ℝ≥0∞) := by
    intro n δ hosc
    let ε : ℝ := epsSeq n
    have hε0 : 0 < ε := epsSeq_pos n
    have hε1 : ε ≤ 1 / 100 := epsSeq_le n
    let dStep : ℝ × ℝ → ℝ≥0 := stepDensity (3 * gridScale ε) (mixedMatrix μ ε (gridScale ε))
    have hdStep_m : Measurable (fun p : BoardSquare => (dStep p.1 : ℝ≥0∞)) :=
      (measurable_stepDensity _ _).coe_nnreal_ennreal.comp measurable_subtype_coe
    have hu_eq : u n = ∫⁻ p : BoardSquare, (f p : ℝ≥0∞) * (dStep p.1 : ℝ≥0∞) ∂boardLebesgue := by
      dsimp [u, γ, approxStepQueenon, densityToProb]
      rw [lintegral_withDensity_eq_lintegral_mul₀ hdStep_m.aemeasurable hf_meas.aemeasurable]
      refine lintegral_congr fun p => by dsimp; exact mul_comm _ _
    have herr_le : ENNReal.ofReal (6 / ((ε ^ 2) * ((3 * gridScale ε : ℕ) : ℝ))) ≤
        ENNReal.ofReal (ε / 10) :=
      ENNReal.ofReal_le_ofReal (gridScale_err_le hε0)
    have hae := stepDensity_mixed_ae_close hperm hε0 hε1 (gridScale_pos ε)
    let Jphi : ℝ≥0∞ :=
      ∫⁻ p : BoardSquare, (f p : ℝ≥0∞) * ENNReal.ofReal (phiVal μ ε p.1) ∂boardLebesgue
    have hphi_b := phiVal_test_bounds μ hε0 hε1 f M hM δ hosc
    have hm_phi : Measurable (fun p : BoardSquare =>
        (f p : ℝ≥0∞) * ENNReal.ofReal (phiVal μ ε p.1)) :=
      hf_meas.mul (ENNReal.measurable_ofReal.comp
        ((continuous_phiVal hperm hε0 hε1).measurable.comp measurable_subtype_coe))
    have hm_corr : Measurable (fun p : BoardSquare => ENNReal.ofReal (corrVal ε p.1)) := by
      have heq : corrVal ε = BoardSquare.indicator (fun z => 1 - psi ε z.1 * psi ε z.2) := by
        ext z; dsimp [corrVal, Set.indicator]; split_ifs <;> rfl
      rw [heq]
      refine (ENNReal.measurable_ofReal.comp
        (Measurable.indicator ?_ measurableSet_boardSquare)).comp measurable_subtype_coe
      have h1 : Continuous (fun z : ℝ × ℝ => psi ε z.1) := (continuous_psi ε).comp continuous_fst
      have h2 : Continuous (fun z : ℝ × ℝ => psi ε z.2) := (continuous_psi ε).comp continuous_snd
      exact (continuous_const.sub (h1.mul h2)).measurable
    have hm_kap : Measurable (fun p : BoardSquare => (kappaDensity p.1 : ℝ≥0∞)) :=
      (measurable_stepDensity 3 kappaMatrix).coe_nnreal_ennreal.comp measurable_subtype_coe
    have hJphi_le_M : Jphi ≤ (M : ℝ≥0∞) := by
      have hg_tot : ∫⁻ p : BoardSquare, (gDensity μ ε p.1 : ℝ≥0∞) ∂boardLebesgue = 1 := by
        rw [lintegral_boardLebesgue (measurable_gDensity hperm hε0 hε1).coe_nnreal_ennreal,
          setLIntegral_congr_fun measurableSet_boardInterval
            (fun x hx => gDensity_row_integral hperm hε0 hε1 hx),
          lintegral_const, Measure.restrict_apply_univ, volume_boardInterval, one_mul]
      calc
        Jphi ≤ ∫⁻ p : BoardSquare, (M : ℝ≥0∞) * (gDensity μ ε p.1 : ℝ≥0∞) ∂boardLebesgue := by
              refine lintegral_mono fun p => mul_le_mul' (ENNReal.coe_le_coe.mpr (hM p)) ?_
              rw [ennreal_gDensity μ hε0 hε1 p.1]
              refine ENNReal.ofReal_le_ofReal ?_
              have hp_mem : p.1 ∈ BoardSquare := p.2
              have hg : gVal μ ε p.1 = (1 - psi ε p.1.1 * psi ε p.1.2) + phiVal μ ε p.1 := by
                dsimp [gVal]; split_ifs; rfl
              have hp1 := psi_nonneg_le_one hε0 hε1 p.2.1
              have hp2 := psi_nonneg_le_one hε0 hε1 p.2.2
              nlinarith
        _ = (M : ℝ≥0∞) := by
              have hmg_p : Measurable (fun p : BoardSquare => (gDensity μ ε p.1 : ℝ≥0∞)) :=
                (measurable_gDensity hperm hε0 hε1).coe_nnreal_ennreal.comp measurable_subtype_coe
              rw [lintegral_const_mul _ hmg_p, hg_tot, mul_one]
    constructor
    · have hae_up : ∀ᵐ p ∂boardLebesgue,
          (f p : ℝ≥0∞) * (dStep p.1 : ℝ≥0∞) ≤
            ((f p : ℝ≥0∞) * ENNReal.ofReal (phiVal μ ε p.1) +
             (M : ℝ≥0∞) * ENNReal.ofReal (corrVal ε p.1)) +
            ((M : ℝ≥0∞) * (ENNReal.ofReal (6 * ε) * (kappaDensity p.1 : ℝ≥0∞)) +
             (M : ℝ≥0∞) * ENNReal.ofReal (ε / 10)) := by
        filter_upwards [hae] with p hp
        have hfp : (f p : ℝ≥0∞) ≤ (M : ℝ≥0∞) := ENNReal.coe_le_coe.mpr (hM p)
        have h1 : (dStep p.1 : ℝ≥0∞) ≤ (mixedDensity μ ε p.1 : ℝ≥0∞) + ENNReal.ofReal (ε / 10) :=
          hp.1.trans (add_le_add le_rfl herr_le)
        have hmix_le : (mixedDensity μ ε p.1 : ℝ≥0∞) ≤
            ENNReal.ofReal (phiVal μ ε p.1) + ENNReal.ofReal (corrVal ε p.1) +
              ENNReal.ofReal (6 * ε) * (kappaDensity p.1 : ℝ≥0∞) := by
          dsimp only [mixedDensity]
          rw [ENNReal.coe_add, ENNReal.coe_mul, ENNReal.coe_mul,
            coe_real_toNNReal_ennreal (by linarith),
            coe_real_toNNReal_ennreal (by linarith)]
          have hw1 : ENNReal.ofReal (1 - 6 * ε) ≤ 1 := by
            rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by linarith)
          have hg_eq : (gDensity μ ε p.1 : ℝ≥0∞) =
              ENNReal.ofReal (phiVal μ ε p.1) + ENNReal.ofReal (corrVal ε p.1) := by
            rw [ennreal_gDensity μ hε0 hε1 p.1]
            have hp_mem : p.1 ∈ BoardSquare := p.2
            have hg : gVal μ ε p.1 = phiVal μ ε p.1 + corrVal ε p.1 := by
              dsimp [gVal, corrVal]; split_ifs; ring
            rw [hg, ENNReal.ofReal_add (phiVal_nonneg μ hε0 p.1) (corrVal_nonneg hε0 hε1 p.1)]
          calc
            ENNReal.ofReal (1 - 6 * ε) * (gDensity μ ε p.1 : ℝ≥0∞) +
                ENNReal.ofReal (6 * ε) * (kappaDensity p.1 : ℝ≥0∞)
                ≤ 1 * (gDensity μ ε p.1 : ℝ≥0∞) +
                    ENNReal.ofReal (6 * ε) * (kappaDensity p.1 : ℝ≥0∞) :=
                  add_le_add (mul_le_mul' hw1 le_rfl) le_rfl
            _ = _ := by rw [one_mul, hg_eq]
        calc
          (f p : ℝ≥0∞) * (dStep p.1 : ℝ≥0∞)
              ≤ (f p : ℝ≥0∞) *
                  ((ENNReal.ofReal (phiVal μ ε p.1) + ENNReal.ofReal (corrVal ε p.1) +
                    ENNReal.ofReal (6 * ε) * (kappaDensity p.1 : ℝ≥0∞)) +
                   ENNReal.ofReal (ε / 10)) :=
                mul_le_mul' le_rfl (h1.trans (add_le_add hmix_le le_rfl))
          _ = ((f p : ℝ≥0∞) * ENNReal.ofReal (phiVal μ ε p.1) +
                (f p : ℝ≥0∞) * ENNReal.ofReal (corrVal ε p.1)) +
              ((f p : ℝ≥0∞) * (ENNReal.ofReal (6 * ε) * (kappaDensity p.1 : ℝ≥0∞)) +
                (f p : ℝ≥0∞) * ENNReal.ofReal (ε / 10)) := by ring
          _ ≤ _ := add_le_add
                (add_le_add le_rfl (mul_le_mul' hfp le_rfl))
                (add_le_add (mul_le_mul' hfp le_rfl) (mul_le_mul' hfp le_rfl))
      rw [hu_eq]
      calc
        (∫⁻ p : BoardSquare, (f p : ℝ≥0∞) * (dStep p.1 : ℝ≥0∞) ∂boardLebesgue)
            ≤ ∫⁻ p : BoardSquare,
                (((f p : ℝ≥0∞) * ENNReal.ofReal (phiVal μ ε p.1) +
                  (M : ℝ≥0∞) * ENNReal.ofReal (corrVal ε p.1)) +
                 ((M : ℝ≥0∞) * (ENNReal.ofReal (6 * ε) * (kappaDensity p.1 : ℝ≥0∞)) +
                  (M : ℝ≥0∞) * ENNReal.ofReal (ε / 10))) ∂boardLebesgue :=
              lintegral_mono_ae hae_up
        _ = (Jphi + (M : ℝ≥0∞) * (∫⁻ p : BoardSquare, ENNReal.ofReal (corrVal ε p.1) ∂boardLebesgue)) +
            ((M : ℝ≥0∞) * (ENNReal.ofReal (6 * ε) * 1) +
             (M : ℝ≥0∞) * ENNReal.ofReal (ε / 10) * 1) := by
              have hm_lhs1 : Measurable (fun p : BoardSquare =>
                  (f p : ℝ≥0∞) * ENNReal.ofReal (phiVal μ ε p.1) +
                    (M : ℝ≥0∞) * ENNReal.ofReal (corrVal ε p.1)) :=
                hm_phi.add (hm_corr.const_mul _)
              have hm_kapc : Measurable (fun p : BoardSquare =>
                  ENNReal.ofReal (6 * ε) * (kappaDensity p.1 : ℝ≥0∞)) :=
                hm_kap.const_mul _
              rw [lintegral_add_left hm_lhs1,
                lintegral_add_left hm_phi, lintegral_const_mul _ hm_corr,
                lintegral_add_right _ measurable_const,
                lintegral_const_mul _ hm_kapc, lintegral_const_mul _ hm_kap,
                hkappa_mass, lintegral_const, huniv_leb]
        _ ≤ (I + ENNReal.ofReal δ) +
            ((M : ℝ≥0∞) * ENNReal.ofReal (4 * ε) +
             (M : ℝ≥0∞) * ENNReal.ofReal (6 * ε) +
             (M : ℝ≥0∞) * ENNReal.ofReal (ε / 10)) := by
              have hc_le := corrVal_total_mass_le hε0 hε1
              rw [mul_one, mul_one]
              calc
                (Jphi + (M : ℝ≥0∞) * (∫⁻ p : BoardSquare, ENNReal.ofReal (corrVal ε p.1) ∂boardLebesgue)) +
                    ((M : ℝ≥0∞) * ENNReal.ofReal (6 * ε) + (M : ℝ≥0∞) * ENNReal.ofReal (ε / 10))
                    = Jphi + ((M : ℝ≥0∞) * (∫⁻ p : BoardSquare, ENNReal.ofReal (corrVal ε p.1) ∂boardLebesgue) +
                        (M : ℝ≥0∞) * ENNReal.ofReal (6 * ε) + (M : ℝ≥0∞) * ENNReal.ofReal (ε / 10)) := by
                      simp only [add_assoc]
                _ ≤ (I + ENNReal.ofReal δ) +
                    ((M : ℝ≥0∞) * ENNReal.ofReal (4 * ε) +
                      (M : ℝ≥0∞) * ENNReal.ofReal (6 * ε) + (M : ℝ≥0∞) * ENNReal.ofReal (ε / 10)) :=
                    add_le_add hphi_b.1
                      (add_le_add (add_le_add (mul_le_mul' le_rfl hc_le) le_rfl) le_rfl)
        _ ≤ I + ENNReal.ofReal δ + ENNReal.ofReal (13 * ε) * (M : ℝ≥0∞) := by
              rw [← mul_add, ← mul_add, mul_comm (M : ℝ≥0∞),
                ← ENNReal.ofReal_add (by positivity) (by positivity),
                ← ENNReal.ofReal_add (by positivity) (by positivity)]
              exact add_le_add le_rfl (mul_le_mul' (ENNReal.ofReal_le_ofReal (by linarith)) le_rfl)
    · have hae_lo : ∀ᵐ p ∂boardLebesgue,
          ENNReal.ofReal (1 - 6 * ε) * ((f p : ℝ≥0∞) * ENNReal.ofReal (phiVal μ ε p.1)) ≤
            (f p : ℝ≥0∞) * (dStep p.1 : ℝ≥0∞) + (M : ℝ≥0∞) * ENNReal.ofReal (ε / 10) := by
        filter_upwards [hae] with p hp
        have hfp : (f p : ℝ≥0∞) ≤ (M : ℝ≥0∞) := ENNReal.coe_le_coe.mpr (hM p)
        have h2 : (mixedDensity μ ε p.1 : ℝ≥0∞) ≤ (dStep p.1 : ℝ≥0∞) + ENNReal.ofReal (ε / 10) :=
          hp.2.trans (add_le_add le_rfl herr_le)
        have hphi_le_mix :
            ENNReal.ofReal (1 - 6 * ε) * ENNReal.ofReal (phiVal μ ε p.1) ≤
              (mixedDensity μ ε p.1 : ℝ≥0∞) := by
          dsimp only [mixedDensity]
          rw [ENNReal.coe_add, ENNReal.coe_mul,
            coe_real_toNNReal_ennreal (by linarith), ennreal_gDensity μ hε0 hε1 p.1]
          have hle_g : ENNReal.ofReal (phiVal μ ε p.1) ≤ ENNReal.ofReal (gVal μ ε p.1) := by
            refine ENNReal.ofReal_le_ofReal ?_
            have hp_mem : p.1 ∈ BoardSquare := p.2
            have hg : gVal μ ε p.1 = (1 - psi ε p.1.1 * psi ε p.1.2) + phiVal μ ε p.1 := by
              dsimp [gVal]; split_ifs; rfl
            have hp1 := psi_nonneg_le_one hε0 hε1 p.2.1
            have hp2 := psi_nonneg_le_one hε0 hε1 p.2.2
            nlinarith
          exact (mul_le_mul' le_rfl hle_g).trans le_self_add
        calc
          ENNReal.ofReal (1 - 6 * ε) * ((f p : ℝ≥0∞) * ENNReal.ofReal (phiVal μ ε p.1))
              = (f p : ℝ≥0∞) * (ENNReal.ofReal (1 - 6 * ε) * ENNReal.ofReal (phiVal μ ε p.1)) := by
                ring
          _ ≤ (f p : ℝ≥0∞) * ((dStep p.1 : ℝ≥0∞) + ENNReal.ofReal (ε / 10)) :=
                mul_le_mul' le_rfl (hphi_le_mix.trans h2)
          _ = (f p : ℝ≥0∞) * (dStep p.1 : ℝ≥0∞) + (f p : ℝ≥0∞) * ENNReal.ofReal (ε / 10) :=
                mul_add _ _ _
          _ ≤ (f p : ℝ≥0∞) * (dStep p.1 : ℝ≥0∞) + (M : ℝ≥0∞) * ENNReal.ofReal (ε / 10) :=
                add_le_add le_rfl (mul_le_mul' hfp le_rfl)
      have hJ_lo : Jphi ≤ u n + ENNReal.ofReal (7 * ε) * (M : ℝ≥0∞) := by
        have hint := lintegral_mono_ae hae_lo
        rw [lintegral_const_mul _ hm_phi,
          lintegral_add_right _ measurable_const, ← hu_eq,
          lintegral_const, huniv_leb, mul_one] at hint
        have h1_split : (1 : ℝ≥0∞) = ENNReal.ofReal (1 - 6 * ε) + ENNReal.ofReal (6 * ε) := by
          rw [← ENNReal.ofReal_add (by linarith) (by positivity)]; norm_num
        calc
          Jphi = 1 * Jphi := (one_mul _).symm
          _ = ENNReal.ofReal (1 - 6 * ε) * Jphi + ENNReal.ofReal (6 * ε) * Jphi := by
                rw [h1_split, add_mul]
          _ ≤ (u n + (M : ℝ≥0∞) * ENNReal.ofReal (ε / 10)) +
                ENNReal.ofReal (6 * ε) * (M : ℝ≥0∞) :=
                add_le_add hint (mul_le_mul' le_rfl hJphi_le_M)
          _ ≤ u n + ENNReal.ofReal (7 * ε) * (M : ℝ≥0∞) := by
                rw [mul_comm (M : ℝ≥0∞), add_assoc, ← add_mul,
                  ← ENNReal.ofReal_add (by positivity) (by positivity)]
                exact add_le_add le_rfl (mul_le_mul' (ENNReal.ofReal_le_ofReal (by linarith)) le_rfl)
      calc
        I ≤ Jphi + ENNReal.ofReal δ + ENNReal.ofReal (2 * ε) * (M : ℝ≥0∞) := hphi_b.2
        _ ≤ (u n + ENNReal.ofReal (7 * ε) * (M : ℝ≥0∞)) + ENNReal.ofReal δ +
              ENNReal.ofReal (2 * ε) * (M : ℝ≥0∞) :=
              add_le_add (add_le_add hJ_lo le_rfl) le_rfl
        _ ≤ u n + ENNReal.ofReal δ + ENNReal.ofReal (13 * ε) * (M : ℝ≥0∞) := by
              have hrearr :
                  (u n + ENNReal.ofReal (7 * ε) * (M : ℝ≥0∞)) + ENNReal.ofReal δ +
                    ENNReal.ofReal (2 * ε) * (M : ℝ≥0∞) =
                  u n + ENNReal.ofReal δ +
                    (ENNReal.ofReal (7 * ε) + ENNReal.ofReal (2 * ε)) * (M : ℝ≥0∞) := by ring
              rw [hrearr, ← ENNReal.ofReal_add (by positivity) (by positivity)]
              exact add_le_add le_rfl (mul_le_mul' (ENNReal.ofReal_le_ofReal (by linarith)) le_rfl)
  have hreal_lim : Tendsto (fun n => (u n).toReal) atTop (𝓝 I.toReal) := by
    rw [Metric.tendsto_atTop]
    intro η hη
    have huc := Metric.uniformContinuous_iff.mp
      (CompactSpace.uniformContinuous_of_continuous f.continuous) (η / 2) (by positivity)
    rcases huc with ⟨r, hr_pos, hr⟩
    obtain ⟨N₁, hN₁⟩ := exists_nat_gt (1 / r)
    obtain ⟨N₂, hN₂⟩ := exists_nat_gt (13 * ((M : ℝ) + 1) / (η / 2))
    refine ⟨max N₁ N₂, fun n hn => ?_⟩
    have hn1 : N₁ < n + 100 := lt_of_le_of_lt (le_max_left N₁ N₂) (by omega)
    have hn2 : N₂ < n + 100 := lt_of_le_of_lt (le_max_right N₁ N₂) (by omega)
    have heps_lt_r : epsSeq n < r := by
      dsimp [epsSeq]
      rw [div_lt_iff₀ (by positivity)]
      have : 1 / r < (n : ℝ) + 100 := by
        have hcast : (N₁ : ℝ) < (n : ℝ) + 100 := by exact_mod_cast hn1
        exact hN₁.trans hcast
      have hmul := mul_lt_mul_of_pos_left this hr_pos
      rwa [mul_one_div_cancel hr_pos.ne'] at hmul
    have heps_tail : 13 * epsSeq n * (M : ℝ) < η / 2 := by
      have h1 : 13 * epsSeq n * ((M : ℝ) + 1) < η / 2 := by
        dsimp [epsSeq]
        have hpos_d : (0 : ℝ) < (n : ℝ) + 100 := by positivity
        have hcast : (N₂ : ℝ) < (n : ℝ) + 100 := by exact_mod_cast hn2
        have hgt : 13 * ((M : ℝ) + 1) / (η / 2) < (n : ℝ) + 100 := hN₂.trans hcast
        rw [div_lt_iff₀ (by positivity)] at hgt
        have hrew : 13 * (1 / ((n : ℝ) + 100)) * ((M : ℝ) + 1) =
            13 * ((M : ℝ) + 1) / ((n : ℝ) + 100) := by ring
        rw [hrew, div_lt_iff₀ hpos_d]
        linarith
      have h2 : 13 * epsSeq n * (M : ℝ) ≤ 13 * epsSeq n * ((M : ℝ) + 1) :=
        mul_le_mul_of_nonneg_left (by linarith) (by have := epsSeq_pos n; positivity)
      exact lt_of_le_of_lt h2 h1
    have hosc : ∀ p q : BoardSquare, dist p q ≤ epsSeq n →
        ((f p : ℝ≥0∞) ≤ (f q : ℝ≥0∞) + ENNReal.ofReal (η / 2) ∧
         (f q : ℝ≥0∞) ≤ (f p : ℝ≥0∞) + ENNReal.ofReal (η / 2)) := by
      intro p q hpq
      have hlt : dist (f p) (f q) < η / 2 := hr (lt_of_le_of_lt hpq heps_lt_r)
      rw [NNReal.dist_eq, abs_lt] at hlt
      rw [← @ENNReal.ofReal_coe_nnreal (f p), ← @ENNReal.ofReal_coe_nnreal (f q),
        ← ENNReal.ofReal_add (NNReal.coe_nonneg _) (by positivity),
        ← ENNReal.ofReal_add (NNReal.coe_nonneg _) (by positivity)]
      exact ⟨ENNReal.ofReal_le_ofReal (by linarith), ENNReal.ofReal_le_ofReal (by linarith)⟩
    have hest := hstep_est n (η / 2) hosc
    let E : ℝ := η / 2 + (13 * epsSeq n) * (M : ℝ)
    have hE_nn : 0 ≤ E := by
      dsimp [E]; have := epsSeq_pos n; positivity
    have hE_lt : E < η := by dsimp [E]; linarith
    have hE_eq : ENNReal.ofReal (η / 2) + ENNReal.ofReal (13 * epsSeq n) * (M : ℝ≥0∞) =
        ENNReal.ofReal E := by
      dsimp [E]
      rw [← @ENNReal.ofReal_coe_nnreal M,
        ← ENNReal.ofReal_mul (by have := epsSeq_pos n; positivity),
        ← ENNReal.ofReal_add (by positivity) (by have := epsSeq_pos n; positivity)]
    have hup_e : u n ≤ I + ENNReal.ofReal E := by
      have h1 := hest.1; rwa [add_assoc, hE_eq] at h1
    have hlo_e : I ≤ u n + ENNReal.ofReal E := by
      have h2 := hest.2; rwa [add_assoc, hE_eq] at h2
    have hup_r : (u n).toReal ≤ I.toReal + E := by
      have hm := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hI_ne_top, ENNReal.ofReal_ne_top⟩) hup_e
      rwa [ENNReal.toReal_add hI_ne_top ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hE_nn] at hm
    have hlo_r : I.toReal ≤ (u n).toReal + E := by
      have hm := ENNReal.toReal_mono
        (ENNReal.add_ne_top.mpr ⟨hu_ne_top n, ENNReal.ofReal_ne_top⟩) hlo_e
      rwa [ENNReal.toReal_add (hu_ne_top n) ENNReal.ofReal_ne_top,
        ENNReal.toReal_ofReal hE_nn] at hm
    rw [Real.dist_eq]
    have habs : |(u n).toReal - I.toReal| ≤ E := abs_le.mpr ⟨by linarith, by linarith⟩
    exact lt_of_le_of_lt habs hE_lt
  have hof := (ENNReal.continuous_ofReal.tendsto I.toReal).comp hreal_lim
  simp only [Function.comp_def, ENNReal.ofReal_toReal hI_ne_top] at hof
  have hcongr_u : (fun n : ℕ => ENNReal.ofReal (u n).toReal) = u := by
    ext n; exact ENNReal.ofReal_toReal (hu_ne_top n)
  rwa [hcongr_u] at hof

end SimkinQueenonClosureImpl.Results.SimkinQueenonClosure
