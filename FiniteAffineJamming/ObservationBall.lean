import FiniteAffineJamming.HorizontalBoundary
import FiniteAffineJamming.WeightedVerticalAveraging

/-!
# Slicing the four-dimensional observation ball

Here `T` is the radius of the ball of observation centers. It is distinct from the
fixed radius `R` of the window used to count packing points.
-/

open MeasureTheory
open Filter
open scoped ENNReal Topology

noncomputable section

namespace FiniteAffineJamming

private abbrev H := Fin 3 → ℝ
private abbrev E4 := EuclideanSpace ℝ (Fin 4)

/-- The closed ball of centers over which window observables are averaged. -/
def observationBall (T : ℝ) : Set E4 := Metric.closedBall 0 T

/-- Radius of the horizontal cross section at center height `t`. -/
def observationSliceRadius (T t : ℝ) : ℝ := Real.sqrt (T ^ 2 - t ^ 2)

private def centerEquiv : (ℝ × H) ≃ᵐ E4 :=
  (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 4 ↦ ℝ) (Fin.last 3)).symm.trans
    (MeasurableEquiv.toLp 2 (Fin 4 → ℝ))

private theorem volume_preserving_centerEquiv : MeasurePreserving centerEquiv := by
  exact ((volume_preserving_piFinSuccAbove (fun _ : Fin 4 ↦ ℝ) (Fin.last 3)).symm).trans
    (PiLp.volume_preserving_toLp (Fin 4))

private theorem centerEquiv_apply (t : ℝ) (x : H) :
    centerEquiv (t, x) = windowCenterAt x t := by
  apply congrArg (WithLp.toLp 2 : (Fin 4 → ℝ) → E4)
  funext i
  fin_cases i <;> rfl

private theorem dist_windowCenterAt_sq (x : H) (t : ℝ) :
    dist (windowCenterAt x t) (0 : E4) ^ 2 =
      dist (WithLp.toLp 2 x : EuclideanSpace ℝ (Fin 3)) 0 ^ 2 + t ^ 2 := by
  have hz : toEuclidean4 (0, 0, 0, 0) = 0 := by
    rw [toEuclidean4, ← WithLp.toLp_zero]
    congr 1
    funext i
    fin_cases i <;> rfl
  rw [windowCenterAt, ← hz, toEuclidean4_dist_sq,
    EuclideanSpace.dist_sq_eq, Fin.sum_univ_three]
  simp [distSq4, sq_abs]

theorem windowCenterAt_mem_observationBall {T : ℝ} (hT : 0 ≤ T) (x : H) (t : ℝ) :
    windowCenterAt x t ∈ observationBall T ↔
      t ∈ Set.Icc (-T) T ∧ x ∈ horizontalBall (observationSliceRadius T t) := by
  change dist (windowCenterAt x t) 0 ≤ T ↔ _ ∧
    dist (WithLp.toLp 2 x : EuclideanSpace ℝ (Fin 3)) 0 ≤ observationSliceRadius T t
  rw [← sq_le_sq₀ dist_nonneg hT, dist_windowCenterAt_sq]
  constructor
  · intro h
    have hdist := sq_nonneg (dist (WithLp.toLp 2 x : EuclideanSpace ℝ (Fin 3)) 0)
    have hsq : t ^ 2 ≤ T ^ 2 := by linarith only [h, hdist]
    have ht : |t| ≤ T := (sq_le_sq₀ (abs_nonneg _) hT).mp (by rwa [sq_abs])
    refine ⟨abs_le.mp ht, ?_⟩
    rw [observationSliceRadius, ← sq_le_sq₀ dist_nonneg (Real.sqrt_nonneg _),
      Real.sq_sqrt (sub_nonneg.mpr hsq)]
    linarith only [h]
  · rintro ⟨ht, hx⟩
    have ht' : |t| ≤ T := abs_le.mpr ht
    have hsq := (sq_le_sq₀ (abs_nonneg _) hT).mpr ht'
    rw [sq_abs] at hsq
    rw [observationSliceRadius, ← sq_le_sq₀ dist_nonneg (Real.sqrt_nonneg _),
      Real.sq_sqrt (sub_nonneg.mpr hsq)] at hx
    linarith only [hx]

private theorem volume_observationBall_ne_top (T : ℝ) : volume (observationBall T) ≠ ∞ := by
  rw [observationBall]
  exact (measure_closedBall_lt_top (μ := volume)).ne

private theorem integrableOn_observationBall_of_bound {f : E4 → ℝ} (hf : Measurable f)
    {C : ℝ} (hb : ∀ y, ‖f y‖ ≤ C) (T : ℝ) :
    IntegrableOn f (observationBall T) volume :=
  Measure.integrableOn_of_bounded (volume_observationBall_ne_top T) hf.aestronglyMeasurable
    (Filter.Eventually.of_forall hb)

private theorem observationBall_slice_integral {f : E4 → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hf : Measurable f) {C : ℝ} (hb : ∀ y, ‖f y‖ ≤ C) :
    ((∫ y in observationBall T, f y) =
      ∫ t in Set.Icc (-T) T, ∫ x in horizontalBall (observationSliceRadius T t),
        f (windowCenterAt x t)) ∧
      IntegrableOn (fun t ↦ ∫ x in horizontalBall (observationSliceRadius T t),
        f (windowCenterAt x t)) (Set.Icc (-T) T) := by
  let S := observationBall T
  have hS : MeasurableSet S := measurableSet_closedBall
  let g := S.indicator f
  have hg : Integrable g volume :=
    (integrable_indicator_iff hS).mpr (integrableOn_observationBall_of_bound hf hb T)
  have hg' : Integrable (g ∘ centerEquiv) (volume.prod volume) :=
    (volume_preserving_centerEquiv.integrable_comp hg.aestronglyMeasurable).mpr hg
  have hslice (t : ℝ) : (∫ x : H, g (centerEquiv (t, x))) =
      (Set.Icc (-T) T).indicator (fun t ↦
        ∫ x in horizontalBall (observationSliceRadius T t), f (windowCenterAt x t)) t := by
    by_cases ht : t ∈ Set.Icc (-T) T
    · rw [Set.indicator_of_mem ht, ← integral_indicator (measurableSet_horizontalBall _)]
      apply integral_congr_ae
      filter_upwards with x
      rw [centerEquiv_apply]
      dsimp only [g]
      by_cases hx : x ∈ horizontalBall (observationSliceRadius T t)
      · rw [Set.indicator_of_mem ((windowCenterAt_mem_observationBall hT x t).mpr ⟨ht, hx⟩),
          Set.indicator_of_mem hx]
      · rw [Set.indicator_of_notMem (fun hy ↦ hx
          ((windowCenterAt_mem_observationBall hT x t).mp hy).2), Set.indicator_of_notMem hx]
    · rw [Set.indicator_of_notMem ht]
      have he (x : H) : g (centerEquiv (t, x)) = 0 := by
        rw [centerEquiv_apply]
        dsimp only [g]
        rw [Set.indicator_of_notMem (fun hy ↦ ht
          ((windowCenterAt_mem_observationBall hT x t).mp hy).1)]
      simp [he]
  constructor
  · rw [← integral_indicator hS, ← volume_preserving_centerEquiv.integral_comp
      centerEquiv.measurableEmbedding]
    change (∫ p, (g ∘ centerEquiv) p ∂volume.prod volume) = _
    rw [integral_prod _ hg']
    simp only [Function.comp_apply, hslice]
    rw [integral_indicator measurableSet_Icc]
  · apply (integrable_indicator_iff measurableSet_Icc).mp
    exact hg'.integral_prod_left.congr
      (Filter.Eventually.of_forall hslice)

/-- The unnormalized actual-count observable integrated over the ball of centers. -/
def observationBallIntegral (ξ : ℤ → LayerType) (R : ℝ) (φ : ℕ → ℝ) (T : ℝ) : ℝ :=
  ∫ y in observationBall T, φ (discreteWindowCount ξ y R)

/-- The part of the ball integral represented by horizontal FCC cell means. -/
def observationCellIntegral (ξ : ℤ → LayerType) (R : ℝ) (φ : ℕ → ℝ) (T : ℝ) : ℝ :=
  ∫ t in Set.Icc (-T) T, volume.real (horizontalBall (observationSliceRadius T t)) *
    verticalCellObservable ξ R φ (t - R)

private theorem observationSliceRadius_sq_le (T t : ℝ) :
    observationSliceRadius T t ^ 2 ≤ T ^ 2 := by
  rw [observationSliceRadius, Real.sq_sqrt']
  exact max_le (sub_le_self _ (sq_nonneg t)) (by positivity)

private theorem observationSliceRadius_le (T t : ℝ) (hT : 0 ≤ T) :
    observationSliceRadius T t ≤ T :=
  (sq_le_sq₀ (Real.sqrt_nonneg _) hT).mp (observationSliceRadius_sq_le T t)

/-- The total horizontal boundary contribution is at most cubic in the averaging radius. -/
theorem observationBallIntegral_sub_cell_bound (R : ℝ) (φ : ℕ → ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (ξ : ℤ → LayerType) (T : ℝ), 0 ≤ T →
      ‖observationBallIntegral ξ R φ T - observationCellIntegral ξ R φ T‖ ≤ K * T ^ 3 := by
  obtain ⟨K, hK, herror⟩ := horizontalBall_observable_error R φ
  obtain ⟨C, _, hC⟩ := countObservable_uniform_bound R φ
  obtain ⟨M, _, hm⟩ := verticalCellObservable_uniform_bound R φ
  refine ⟨2 * K, by positivity, ?_⟩
  intro ξ T hT
  let I := Set.Icc (-T) T
  let f : E4 → ℝ := fun y ↦ φ (discreteWindowCount ξ y R)
  let b : ℝ → ℝ := fun t ↦ volume.real (horizontalBall (observationSliceRadius T t)) *
    verticalCellObservable ξ R φ (t - R)
  have hf : Measurable f := (measurable_of_countable φ).comp
    (measurable_discreteWindowCount_joint measurable_const measurable_id measurable_const)
  obtain ⟨haeq, ha⟩ := observationBall_slice_integral hT hf (hC ξ)
  have hb :
      IntegrableOn b I volume := by
    have hv (t : ℝ) : volume.real (horizontalBall (observationSliceRadius T t)) =
        observationSliceRadius T t ^ 3 * (Real.pi * 4 / 3) := by
      rw [volumeReal_horizontalBall,
        max_eq_right (show 0 ≤ observationSliceRadius T t from Real.sqrt_nonneg _)]
    have hmc : Measurable (fun t : ℝ ↦ verticalCellObservable ξ R φ (t - R)) :=
      (measurable_verticalCellObservable ξ R φ).comp (measurable_id.sub_const R)
    have hbr : Measurable (fun t : ℝ ↦ observationSliceRadius T t ^ 3 * (Real.pi * 4 / 3)) :=
      ((by fun_prop : Continuous fun t : ℝ ↦ (Real.sqrt (T ^ 2 - t ^ 2)) ^ 3 *
        (Real.pi * 4 / 3))).measurable
    refine Measure.integrableOn_of_bounded (μ := volume) (M := T ^ 3 * (Real.pi * 4 / 3) * M)
      (isCompact_Icc.measure_lt_top.ne) ?_ ?_
    · have hh : Measurable (fun t : ℝ ↦ observationSliceRadius T t ^ 3 *
          (Real.pi * 4 / 3) * verticalCellObservable ξ R φ (t - R)) := hbr.mul hmc
      simpa only [b, hv] using hh.aestronglyMeasurable
    · apply Filter.Eventually.of_forall
      intro t
      dsimp only [b]
      have hr : 0 ≤ observationSliceRadius T t := Real.sqrt_nonneg _
      rw [hv, norm_mul, Real.norm_of_nonneg
        (mul_nonneg (pow_nonneg hr 3)
          (by positivity : 0 ≤ Real.pi * 4 / 3))]
      apply mul_le_mul _ (hm ξ _) (norm_nonneg _)
        (mul_nonneg (pow_nonneg hT _) (by positivity))
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (Real.sqrt_nonneg _) (observationSliceRadius_le T t hT) 3)
        (by positivity)
  have : IsFiniteMeasure (volume.restrict I) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact isCompact_Icc.measure_lt_top⟩
  change ‖(∫ y in observationBall T, f y) - (∫ t in I, b t)‖ ≤ _
  rw [haeq, ← integral_sub ha hb]
  calc
    _ ≤ K * T ^ 2 * (volume.restrict I).real Set.univ :=
      norm_integral_le_of_norm_le_const (Filter.Eventually.of_forall fun t ↦
        (herror ξ t _ (Real.sqrt_nonneg _)).trans
          (mul_le_mul_of_nonneg_left (observationSliceRadius_sq_le T t) hK))
    _ = _ := by
      rw [measureReal_restrict_apply_univ]
      change K * T ^ 2 * volume.real (Set.Icc (-T) T) = _
      rw [Real.volume_real_Icc, max_eq_left (by linarith : 0 ≤ T - -T)]
      ring

/-- The fixed cross-section profile of the unit four-ball. -/
def observationProfile (u : ℝ) : ℝ := Real.sqrt (1 - u ^ 2) ^ 3

private theorem volumeReal_horizontalSlice (T : ℝ) (hT : 0 ≤ T) (u : ℝ) :
    volume.real (horizontalBall (observationSliceRadius T (T * u))) =
      (T ^ 3 * (Real.pi * 4 / 3)) * observationProfile u := by
  have hr : 0 ≤ observationSliceRadius T (T * u) := Real.sqrt_nonneg _
  rw [volumeReal_horizontalBall, max_eq_right hr, observationSliceRadius,
    show T ^ 2 - (T * u) ^ 2 = T ^ 2 * (1 - u ^ 2) by ring,
    Real.sqrt_mul (sq_nonneg T), Real.sqrt_sq hT, observationProfile]
  ring

theorem observationCellIntegral_eq_profile (ξ : ℤ → LayerType) (R : ℝ) (φ : ℕ → ℝ)
    {T : ℝ} (hT : 0 < T) :
    observationCellIntegral ξ R φ T =
      (T ^ 4 * (Real.pi * 4 / 3)) *
        ∫ u in -1..1, observationProfile u * verticalCellObservable ξ R φ (T * u - R) := by
  let f : ℝ → ℝ := fun t ↦ volume.real (horizontalBall (observationSliceRadius T t)) *
    verticalCellObservable ξ R φ (t - R)
  have hchange := intervalIntegral.smul_integral_comp_mul_left (f := f)
    (a := -1) (b := 1) T
  have hs : (∫ u in -1..1, f (T * u)) =
      (T ^ 3 * (Real.pi * 4 / 3)) *
        ∫ u in -1..1, observationProfile u * verticalCellObservable ξ R φ (T * u - R) := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro u _
    dsimp only [f]
    rw [volumeReal_horizontalSlice T hT.le, mul_assoc]
  unfold observationCellIntegral
  change (∫ t in Set.Icc (-T) T, f t) = _
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le
    (show -T ≤ T by linarith)]
  rw [mul_neg_one, mul_one, smul_eq_mul, hs] at hchange
  rw [← hchange]
  ring

theorem volumeReal_observationBall_pos {T : ℝ} (hT : 0 < T) :
    0 < volume.real (observationBall T) := by
  exact ENNReal.toReal_pos (Metric.measure_closedBall_pos volume _ hT).ne'
    (volume_observationBall_ne_top T)

theorem volumeReal_observationBall_scale {T : ℝ} (hT : 0 ≤ T) :
    volume.real (observationBall T) = T ^ 4 * volume.real (observationBall 1) := by
  rw [measureReal_def, measureReal_def, observationBall, observationBall,
    EuclideanSpace.volume_closedBall, EuclideanSpace.volume_closedBall]
  simp only [Fintype.card_fin, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.ofReal_one,
    one_pow, one_mul, ENNReal.toReal_ofReal hT]

theorem volumeReal_observationBall_one :
    volume.real (observationBall 1) = (Real.pi * 4 / 3) * ∫ u in -1..1, observationProfile u := by
  have h := (observationBall_slice_integral (T := 1) zero_le_one
    (f := fun _ ↦ 1) measurable_const (C := 1) (by simp)).1
  simp only [integral_const, measureReal_restrict_apply_univ, smul_eq_mul, mul_one] at h
  rw [h, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num),
    ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro u _
  simpa using volumeReal_horizontalSlice 1 zero_le_one u

/-- Average of an actual-count observable over a four-dimensional ball of centers. -/
def observationBallAverage (ξ : ℤ → LayerType) (R : ℝ) (φ : ℕ → ℝ) (T : ℝ) : ℝ :=
  observationBallIntegral ξ R φ T / volume.real (observationBall T)

/-- Actual count variance centered at the mean over the same observation ball. -/
def observationBallVariance (ξ : ℤ → LayerType) (R T : ℝ) : ℝ :=
  let m := observationBallAverage ξ R (fun n ↦ (n : ℝ)) T
  observationBallAverage ξ R (fun n ↦ ((n : ℝ) - m) ^ 2) T

theorem observationBallVariance_eq (ξ : ℤ → LayerType) (R m : ℝ) {T : ℝ} (hT : 0 < T) :
    observationBallVariance ξ R T =
      observationBallAverage ξ R (fun n ↦ ((n : ℝ) - m) ^ 2) T -
        (observationBallAverage ξ R (fun n ↦ (n : ℝ)) T - m) ^ 2 := by
  let μ := (volume : Measure E4).restrict (observationBall T)
  let f : E4 → ℝ := fun y ↦ discreteWindowCount ξ y R
  let v := volume.real (observationBall T)
  let a := (∫ y, f y ∂μ) / v
  have hv : v ≠ 0 := (volumeReal_observationBall_pos hT).ne'
  have hi (φ : ℕ → ℝ) : Integrable (fun y : E4 ↦ φ (discreteWindowCount ξ y R)) μ := by
    obtain ⟨C, _, hC⟩ := countObservable_uniform_bound R φ
    exact integrableOn_observationBall_of_bound
      ((measurable_of_countable φ).comp
        (measurable_discreteWindowCount_joint measurable_const measurable_id measurable_const))
      (hC ξ) T
  have hconst (c : ℝ) : ∫ _ : E4, c ∂μ = v * c := by
    rw [integral_const, smul_eq_mul]
    exact congrArg (· * c) (measureReal_restrict_apply_univ _)
  have hexpand (b : ℝ) :
      (∫ y, (f y - b) ^ 2 ∂μ) = (∫ y, (f y) ^ 2 ∂μ) -
        (2 * b) * (∫ y, f y ∂μ) + v * b ^ 2 := by
    have he (y : E4) : (f y - b) ^ 2 = f y ^ 2 - (2 * b) * f y + b ^ 2 := by ring
    simp_rw [he]
    have hc : Integrable (fun _ : E4 ↦ b ^ 2) μ := hi (fun _ ↦ b ^ 2)
    have h1 : Integrable f μ := hi (fun n ↦ (n : ℝ))
    have h2 : Integrable (fun y ↦ f y ^ 2) μ := hi (fun n ↦ (n : ℝ) ^ 2)
    have h3 : Integrable (fun y ↦ (2 * b) * f y) μ := h1.const_mul _
    have hdiff := integral_sub h2 h3
    exact (integral_add (h2.sub h3) hc).trans
      (by rw [hconst]; simpa only [Pi.sub_apply, integral_const_mul] using
        congrArg (· + v * b ^ 2) hdiff)
  change (∫ y, (f y - a) ^ 2 ∂μ) / v = (∫ y, (f y - m) ^ 2 ∂μ) / v - (a - m) ^ 2
  rw [hexpand, hexpand]
  dsimp only [a]
  field_simp
  ring

theorem tendsto_observationBallAverage_sub_cell (ξ : ℤ → LayerType) (R : ℝ) (φ : ℕ → ℝ) :
    Tendsto (fun T ↦ observationBallAverage ξ R φ T -
      observationCellIntegral ξ R φ T / volume.real (observationBall T)) atTop (𝓝 0) := by
  obtain ⟨K, _, hK⟩ := observationBallIntegral_sub_cell_bound R φ
  have hv := volumeReal_observationBall_pos (T := 1) zero_lt_one
  have hsmall : Tendsto (fun T : ℝ ↦ (K / volume.real (observationBall 1)) * T⁻¹)
      atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero (𝕜 := ℝ)).const_mul (K / volume.real (observationBall 1))
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero' (Filter.Eventually.of_forall (fun _ ↦ norm_nonneg _)) _ hsmall
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
  rw [observationBallAverage, ← sub_div, norm_div,
    Real.norm_of_nonneg (volumeReal_observationBall_pos hT).le,
    volumeReal_observationBall_scale hT.le]
  calc
    _ ≤ K * T ^ 3 / (T ^ 4 * volume.real (observationBall 1)) :=
      div_le_div_of_nonneg_right (hK ξ T hT.le) (by positivity)
    _ = _ := by field_simp [hT.ne', hv.ne']

private theorem observationProfile_eq_fourBallVerticalProfile {u : ℝ}
    (hu : u ∈ Set.uIcc (-1 : ℝ) 1) :
    observationProfile u = fourBallVerticalProfile u := by
  rw [Set.uIcc_of_le (by norm_num)] at hu
  have h : 0 ≤ 1 - u ^ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hu.2) (show 0 ≤ u + 1 by linarith [hu.1])]
  rw [observationProfile, fourBallVerticalProfile, Real.sqrt_eq_rpow,
    ← Real.rpow_natCast, ← Real.rpow_mul h]
  norm_num

/-- One fixed bi-infinite stack realizes the exact roof-law mean of every count
observable as an average over four-dimensional closed balls of centers. -/
theorem exists_stack_observationBall_averages_with_cofinal_words :
    ∃ ξ : ℤ → LayerType, HasCofinalLayerWords ξ ∧ ∀ (R : ℝ) (φ : ℕ → ℝ),
      Tendsto (observationBallAverage ξ R φ) atTop (𝓝 (meanSlabObservable R φ / meanGap)) := by
  obtain ⟨ξ, hw, hξ⟩ := exists_stack_verticalAverages_with_cofinal_words
  refine ⟨ξ, hw, fun R φ ↦ ?_⟩
  obtain ⟨C, _, hC⟩ := verticalCellObservable_uniform_bound R φ
  let W := ∫ u in (-1 : ℝ)..1, fourBallVerticalProfile u
  have hW : 0 < W := integral_fourBallVerticalProfile_pos
  have hweight := tendsto_weighted_vertical_average (measurable_verticalCellObservable ξ R φ)
    (hC ξ) (hξ R φ).1 (hξ R φ).2 fourBallVerticalProfile contDiff_fourBallVerticalProfile (-R)
  have hunit : volume.real (observationBall 1) = (Real.pi * 4 / 3) * W := by
    rw [volumeReal_observationBall_one]
    congr 1
    exact intervalIntegral.integral_congr fun _ hu ↦ observationProfile_eq_fourBallVerticalProfile hu
  have hnorm : Tendsto (fun T ↦ observationCellIntegral ξ R φ T /
      volume.real (observationBall T)) atTop (𝓝 (meanSlabObservable R φ / meanGap)) := by
    have hlim := hweight.div_const W
    rw [mul_div_cancel_right₀ _ hW.ne'] at hlim
    refine hlim.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
    rw [observationCellIntegral_eq_profile ξ R φ hT, volumeReal_observationBall_scale hT.le,
      hunit, ← mul_assoc]
    have he : (∫ u in -1..1, observationProfile u * verticalCellObservable ξ R φ (T * u - R)) =
        ∫ u in -1..1, fourBallVerticalProfile u * verticalCellObservable ξ R φ (T * u + -R) := by
      apply intervalIntegral.integral_congr
      intro u hu
      simp only [observationProfile_eq_fourBallVerticalProfile hu, sub_eq_add_neg]
    rw [he, mul_div_mul_left _ _ (by positivity : T ^ 4 * (Real.pi * 4 / 3) ≠ 0)]
  have h := (tendsto_observationBallAverage_sub_cell ξ R φ).add hnorm
  simpa only [sub_add_cancel, zero_add] using h

/-- A single fixed packing realizes both the limiting spatial mean and the limiting
spatial variance of actual closed-ball counts, with an eventual `c R^7` lower bound. -/
theorem exists_stack_spatial_count_variance_with_cofinal_words :
    ∃ (ξ : ℤ → LayerType) (m V : ℝ → ℝ) (c R₀ : ℝ),
      HasCofinalLayerWords ξ ∧ 0 < c ∧ 4 ≤ R₀ ∧
      (∀ R, Tendsto (observationBallAverage ξ R (fun n ↦ (n : ℝ))) atTop (𝓝 (m R)) ∧
        Tendsto (observationBallAverage ξ R (fun n ↦ ((n : ℝ) - m R) ^ 2))
          atTop (𝓝 (V R)) ∧
        Tendsto (observationBallVariance ξ R) atTop (𝓝 (V R))) ∧
      (∀ R, R₀ ≤ R → c * R ^ 7 ≤ V R) ∧
      Tendsto (fun R ↦ V R / R ^ 4) atTop atTop := by
  obtain ⟨ξ, hw, hξ⟩ := exists_stack_observationBall_averages_with_cofinal_words
  obtain ⟨c, R₀, hc, h₀, hroof⟩ := roofActualCenteredSecondMoment_ge_R7
  let m (R : ℝ) : ℝ := meanSlabObservable R (fun n ↦ (n : ℝ)) / meanGap
  let V (R : ℝ) : ℝ := roofActualCenteredSecondMoment R (m R)
  have hV (R : ℝ) : meanSlabObservable R (fun n ↦ ((n : ℝ) - m R) ^ 2) / meanGap = V R := by
    unfold meanSlabObservable V roofActualCenteredSecondMoment
    rw [div_div]
  refine ⟨ξ, m, V, c, R₀, hw, hc, h₀, fun R ↦ ⟨hξ R _, ?_, ?_⟩,
    fun R hR ↦ hroof R hR (m R), ?_⟩
  · rw [← hV]
    exact hξ R _
  · have hmean : Tendsto (observationBallAverage ξ R (fun n ↦ (n : ℝ))) atTop (𝓝 (m R)) :=
      hξ R _
    have hmoment : Tendsto (observationBallAverage ξ R (fun n ↦ ((n : ℝ) - m R) ^ 2))
        atTop (𝓝 (V R)) := hV R ▸ hξ R _
    have h := hmoment.sub ((hmean.sub_const (m R)).pow 2)
    simp only [sub_self, zero_pow (by decide : 2 ≠ 0), sub_zero] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
    exact (observationBallVariance_eq ξ R (m R) hT).symm
  · refine tendsto_atTop_mono' atTop (f₁ := fun R : ℝ ↦ c * R ^ 3) ?_
      ((tendsto_pow_atTop (by decide : 3 ≠ 0)).const_mul_atTop hc)
    filter_upwards [eventually_ge_atTop R₀] with R hR
    have hpos : 0 < R := by linarith
    rw [le_div_iff₀ (by positivity : 0 < R ^ 4)]
    calc
      c * R ^ 3 * R ^ 4 = c * R ^ 7 := by ring
      _ ≤ V R := hroof R hR (m R)

/-- Spatial count mean and variance convergence for a fixed stack with arbitrarily high
tetrahedral interfaces along both directions. -/
theorem exists_stack_spatial_count_variance_with_high_T :
    ∃ (ξ : ℤ → LayerType) (m V : ℝ → ℝ) (c R₀ : ℝ),
      HasArbitrarilyHighTInterfaces ξ ∧ 0 < c ∧ 4 ≤ R₀ ∧
      (∀ R, Tendsto (observationBallAverage ξ R (fun n ↦ (n : ℝ))) atTop (𝓝 (m R)) ∧
        Tendsto (observationBallAverage ξ R (fun n ↦ ((n : ℝ) - m R) ^ 2))
          atTop (𝓝 (V R)) ∧
        Tendsto (observationBallVariance ξ R) atTop (𝓝 (V R))) ∧
      (∀ R, R₀ ≤ R → c * R ^ 7 ≤ V R) ∧
      Tendsto (fun R ↦ V R / R ^ 4) atTop atTop := by
  obtain ⟨ξ, m, V, c, R₀, hw, h⟩ := exists_stack_spatial_count_variance_with_cofinal_words
  exact ⟨ξ, m, V, c, R₀, hw.high_T, h⟩

/-- Fixed bi-infinite stack realizing convergent observation-ball variance bounded below by `c R^7`
for all `R ≥ R₀`, implying `V(R) / R^4 → ∞`. -/
theorem exists_stack_spatial_count_variance :
    ∃ (ξ : ℤ → LayerType) (m V : ℝ → ℝ) (c R₀ : ℝ),
      0 < c ∧ 4 ≤ R₀ ∧
      (∀ R, Tendsto (observationBallAverage ξ R (fun n ↦ (n : ℝ))) atTop (𝓝 (m R)) ∧
        Tendsto (observationBallAverage ξ R (fun n ↦ ((n : ℝ) - m R) ^ 2))
          atTop (𝓝 (V R)) ∧
        Tendsto (observationBallVariance ξ R) atTop (𝓝 (V R))) ∧
      (∀ R, R₀ ≤ R → c * R ^ 7 ≤ V R) ∧
      Tendsto (fun R ↦ V R / R ^ 4) atTop atTop := by
  obtain ⟨ξ,m,V,c,R₀,_,h⟩ := exists_stack_spatial_count_variance_with_high_T
  exact ⟨ξ,m,V,c,R₀,h⟩

end FiniteAffineJamming
