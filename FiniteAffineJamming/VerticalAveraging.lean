import FiniteAffineJamming.SlabFrequencies

/-!
# Exact vertical slab integrals of the horizontal count average
-/

open scoped ENNReal
open scoped Topology
open MeasureTheory
open Filter

noncomputable section

namespace FiniteAffineJamming

private theorem isAddFundamentalDomain_fccCell_translate (s : Fin 3 → ℝ) :
    IsAddFundamentalDomain fccLattice ((fun x ↦ s + x) '' fccCell) volume := by
  apply IsAddFundamentalDomain.mk'
  · exact ((measurableEmbedding_addLeft s).measurableSet_image.mpr
      (ZSpan.fundamentalDomain_measurableSet fccBasis)).nullMeasurableSet
  · intro x
    have h := ZSpan.exist_unique_vadd_mem_fundamentalDomain fccBasis (x - s)
    change ∃! g : fccLattice, (g : Fin 3 → ℝ) + (x - s) ∈ fccCell at h
    refine (existsUnique_congr fun g ↦ ?_).mp h
    change (g : Fin 3 → ℝ) + (x - s) ∈ fccCell ↔
      (g : Fin 3 → ℝ) + x ∈ (fun y ↦ s + y) '' fccCell
    constructor
    · intro hg
      exact ⟨_, hg, by change s + ((g : Fin 3 → ℝ) + (x - s)) = _; abel⟩
    · rintro ⟨u, hu, he⟩
      change s + u = (g : Fin 3 → ℝ) + x at he
      have hu' : (g : Fin 3 → ℝ) + (x - s) = u := by
        calc
          _ = ((g : Fin 3 → ℝ) + x) - s := by abel
          _ = (s + u) - s := by rw [← he]
          _ = u := add_sub_cancel_left s u
      rwa [hu']

/-- The FCC cell mean of a lattice-periodic observable is independent of horizontal origin. -/
theorem integral_fccCell_translate (s : Fin 3 → ℝ) (f : (Fin 3 → ℝ) → ℝ)
    (hf : ∀ g : fccLattice, ∀ x, f ((g : Fin 3 → ℝ) + x) = f x) :
    (∫ x, f (s + x) ∂fccCellProbability) = ∫ x, f x ∂fccCellProbability := by
  have hD := ZSpan.isAddFundamentalDomain' fccBasis (volume : Measure (Fin 3 → ℝ))
  unfold fccCellProbability
  simp only [integral_smul_measure]
  congr 1
  calc
    _ = ∫ x in ((fun y ↦ s + y) '' fccCell), f x := by
      exact ((measurePreserving_add_left volume s).setIntegral_image_emb
        (measurableEmbedding_addLeft s) f fccCell).symm
    _ = _ := (isAddFundamentalDomain_fccCell_translate s).setIntegral_eq hD hf

private theorem stackLayerOrigin_add_windowCenter (ξ : ℤ → LayerType) (k : ℤ)
    (x : Fin 3 → ℝ) (t : ℝ) :
    stackLayerOrigin ξ k + windowCenterAt x t =
      windowCenterAt
        (![(cumShift ξ k).1, (cumShift ξ k).2.1, (cumShift ξ k).2.2] + x)
        (cumHeight ξ k + t) := by
  simp only [stackLayerOrigin, windowCenterAt, toEuclidean4, ← WithLp.toLp_add]
  apply congrArg (WithLp.toLp 2 : (Fin 4 → ℝ) → EuclideanSpace ℝ (Fin 4))
  funext i
  fin_cases i <;> simp

/-- Horizontal count average as a function of the lower tip's absolute height. -/
def verticalCellObservable (ξ : ℤ → LayerType) (R : ℝ) (φ : ℕ → ℝ) (z : ℝ) : ℝ :=
  ∫ x, φ (discreteWindowCount ξ (windowCenterAt x (R + z)) R) ∂fccCellProbability

theorem slabCellObservable_eq_verticalCellObservable (ξ : ℤ → LayerType) (k : ℤ)
    (R : ℝ) (φ : ℕ → ℝ) (d : ℝ) :
    slabCellObservable (shiftLayers ξ k) R φ d =
      verticalCellObservable ξ R φ (cumHeight ξ k - d) := by
  unfold slabCellObservable verticalCellObservable
  simp_rw [discreteWindowCount_reindex ξ k, stackLayerOrigin_add_windowCenter,
    show cumHeight ξ k + (R - d) = R + (cumHeight ξ k - d) by ring]
  exact integral_fccCell_translate _
    (fun x ↦ φ (discreteWindowCount ξ (windowCenterAt x (R + (cumHeight ξ k - d))) R))
    (fun g x ↦ congrArg φ (discreteWindowCount_fccPeriodic ξ g x _ R).symm)

/-- Each exact slab observable is the vertical integral of the horizontal mean over that
slab in absolute coordinates. -/
theorem slabObservable_eq_vertical_integral (ξ : ℤ → LayerType) (k : ℤ)
    (R : ℝ) (φ : ℕ → ℝ) :
    slabObservable (shiftLayers ξ (k + 1)) R φ =
      ∫ z in cumHeight ξ k..cumHeight ξ (k + 1), verticalCellObservable ξ R φ z := by
  unfold slabObservable
  simp_rw [slabCellObservable_eq_verticalCellObservable]
  rw [intervalIntegral.integral_comp_sub_left, sub_zero]
  have he : shiftLayers ξ (k + 1) (-1) = ξ k := by simp [shiftLayers]
  rw [he, show cumHeight ξ (k + 1) - layerHeight (ξ k) = cumHeight ξ k by
    rw [cumHeight_succ]; ring]

/-- A fixed function of the actual count is uniformly bounded at every center. -/
theorem countObservable_uniform_bound (R : ℝ) (φ : ℕ → ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (ξ : ℤ → LayerType) y,
      ‖φ (discreteWindowCount ξ y R)‖ ≤ C := by
  obtain ⟨M, hM⟩ := discreteWindowCount_uniformly_bounded R
  let C := ∑ k ∈ Finset.range (M + 1), ‖φ k‖
  exact ⟨C, Finset.sum_nonneg (fun _ _ ↦ norm_nonneg _), fun ξ y ↦
    Finset.single_le_sum (fun k _ ↦ norm_nonneg (φ k))
      (Finset.mem_range.mpr (Nat.lt_succ_of_le (hM ξ y)))⟩

theorem measurable_verticalCellObservable (ξ : ℤ → LayerType) (R : ℝ) (φ : ℕ → ℝ) :
    Measurable (verticalCellObservable ξ R φ) := by
  have he : verticalCellObservable ξ R φ = fun z ↦ slabCellObservable ξ R φ (-z) := by
    funext z
    simp only [verticalCellObservable, slabCellObservable, sub_neg_eq_add]
  rw [he]
  exact (measurable_slabCellObservable ξ R φ).comp measurable_neg

/-- The horizontal mean stays uniformly bounded along the entire vertical axis. -/
theorem verticalCellObservable_uniform_bound (R : ℝ) (φ : ℕ → ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (ξ : ℤ → LayerType) z, ‖verticalCellObservable ξ R φ z‖ ≤ C := by
  obtain ⟨C, hC, hbound⟩ := countObservable_uniform_bound R φ
  refine ⟨C, hC, fun ξ z ↦ ?_⟩
  have h := norm_integral_le_of_norm_le_const (μ := fccCellProbability)
    (ae_of_all _ (fun x ↦ hbound ξ (windowCenterAt x (R + z))))
  simpa only [verticalCellObservable, measureReal_def, measure_univ, ENNReal.toReal_one, mul_one]
    using h

theorem intervalIntegrable_verticalCellObservable (ξ : ℤ → LayerType) (R : ℝ)
    (φ : ℕ → ℝ) (a b : ℝ) :
    IntervalIntegrable (verticalCellObservable ξ R φ) volume a b := by
  obtain ⟨C, _, hbound⟩ := verticalCellObservable_uniform_bound R φ
  rw [intervalIntegrable_iff]
  have : IsFiniteMeasure ((volume : Measure ℝ).restrict (Set.uIoc a b)) := ⟨by
    rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, Set.uIoc, Real.volume_Ioc]
    exact ENNReal.ofReal_lt_top⟩
  exact (integrable_const C).mono'
    (measurable_verticalCellObservable ξ R φ).aestronglyMeasurable
    (ae_of_all _ (hbound ξ))

theorem integral_height_zero_to_layer (ξ : ℤ → LayerType) (R : ℝ) (φ : ℕ → ℝ) (n : ℕ) :
    (∫ z in 0..cumHeight ξ (n : ℤ), verticalCellObservable ξ R φ z) =
      ∑ k ∈ Finset.range n, slabObservable (shiftLayers ξ ((k : ℤ) + 1)) R φ := by
  induction n with
  | zero =>
    rw [Nat.cast_zero, show cumHeight ξ 0 = 0 from cumReal_zero _]
    simp
  | succ n ih =>
    rw [Nat.cast_succ, Finset.sum_range_succ, ← ih, slabObservable_eq_vertical_integral]
    exact (intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_verticalCellObservable ξ R φ _ _)
      (intervalIntegrable_verticalCellObservable ξ R φ _ _)).symm

theorem integral_height_layer_to_zero (ξ : ℤ → LayerType) (R : ℝ) (φ : ℕ → ℝ) (n : ℕ) :
    (∫ z in cumHeight ξ (-(n : ℤ))..0, verticalCellObservable ξ R φ z) =
      ∑ k ∈ Finset.range n, slabObservable (shiftLayers ξ (-(k : ℤ))) R φ := by
  induction n with
  | zero =>
    rw [Nat.cast_zero, neg_zero, show cumHeight ξ 0 = 0 from cumReal_zero _]
    simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ← ih]
    let a := cumHeight ξ (-(n.succ : ℤ))
    let b := cumHeight ξ (-(n : ℤ))
    have h : slabObservable (shiftLayers ξ (-(n : ℤ))) R φ =
        ∫ z in a..b, verticalCellObservable ξ R φ z := by
      have he := slabObservable_eq_vertical_integral ξ (-(n.succ : ℤ)) R φ
      rw [show -(n.succ : ℤ) + 1 = -(n : ℤ) by omega] at he
      exact he
    rw [h]
    exact (intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_verticalCellObservable ξ R φ a b)
      (intervalIntegrable_verticalCellObservable ξ R φ b 0)).symm.trans (add_comm _ _)

theorem cumHeight_nat_eq_sum (ξ : ℤ → LayerType) (n : ℕ) :
    cumHeight ξ (n : ℤ) = ∑ k ∈ Finset.range n, layerHeight (ξ (k : ℤ)) := rfl

theorem neg_cumHeight_neg_nat_eq_sum (ξ : ℤ → LayerType) (n : ℕ) :
    -cumHeight ξ (-(n : ℤ)) =
      ∑ k ∈ Finset.range n, layerHeight (ξ (-1 - (k : ℤ))) := by
  induction n with
  | zero =>
    rw [Nat.cast_zero, neg_zero, show cumHeight ξ 0 = 0 from cumReal_zero _]
    simp
  | succ n ih =>
    have h := cumHeight_succ ξ (-(n.succ : ℤ))
    rw [show -(n.succ : ℤ) + 1 = -(n : ℤ) by omega,
      show -(n.succ : ℤ) = -1 - (n : ℤ) by omega] at h
    rw [Finset.sum_range_succ, ← ih, show -(n.succ : ℤ) = -1 - (n : ℤ) by omega]
    linarith

/-- T interfaces occur above every prescribed layer. -/
def HasArbitrarilyHighTInterfaces (ξ : ℤ → LayerType) : Prop :=
  ∀ L : ℤ, ∃ n ≥ L, ξ n = .T

theorem HasCofinalLayerWords.high_T {ξ : ℤ → LayerType} (hw : HasCofinalLayerWords ξ) :
    HasArbitrarilyHighTInterfaces ξ := by
  intro L
  obtain ⟨n, hn, ht⟩ := (hw 1 (fun _ => .T) L).1
  exact ⟨n, hn, by simpa using ht 0⟩

/-- One stack gives the predicted mean per unit of physical height in both directions,
at the successive layer heights. The same stack applies to every count observable. -/
theorem exists_stack_verticalAverages_at_layers_with_cofinal_words :
    ∃ ξ : ℤ → LayerType, HasCofinalLayerWords ξ ∧ ∀ (R : ℝ) (φ : ℕ → ℝ),
      Tendsto (fun n : ℕ ↦
        (∫ z in 0..cumHeight ξ (n : ℤ), verticalCellObservable ξ R φ z) /
          cumHeight ξ (n : ℤ)) atTop (𝓝 (meanSlabObservable R φ / meanGap)) ∧
      Tendsto (fun n : ℕ ↦
        (∫ z in cumHeight ξ (-(n : ℤ))..0, verticalCellObservable ξ R φ z) /
          (-cumHeight ξ (-(n : ℤ)))) atTop (𝓝 (meanSlabObservable R φ / meanGap)) := by
  obtain ⟨ξ, hw, hs, hg⟩ := exists_stack_slabAverages_and_gapAverages_with_cofinal_words
  refine ⟨ξ, hw, fun R φ ↦ ⟨?_, ?_⟩⟩
  · have ha := (hs R φ true 0).div (hg true 0) meanGap_pos.ne'
    refine ha.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    have hn' : (n : ℝ) ≠ 0 := by positivity
    rw [integral_height_zero_to_layer, cumHeight_nat_eq_sum]
    simp only [Pi.div_apply, directedWordStart, ite_true, zero_add,
      div_div_div_cancel_right₀ hn']
  · have ha := (hs R φ false (-1)).div (hg false (-1)) meanGap_pos.ne'
    refine ha.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    have hn' : (n : ℝ) ≠ 0 := by positivity
    have hidx (k : ℕ) : -1 - (k : ℤ) + 1 = -(k : ℤ) := by omega
    rw [integral_height_layer_to_zero, neg_cumHeight_neg_nat_eq_sum]
    simp only [Pi.div_apply, directedWordStart, Bool.false_eq_true, ite_false, hidx,
      div_div_div_cancel_right₀ hn']

private theorem div_atTop_zero_of_eventually_abs_le {g : ℝ → ℝ} {C : ℝ}
    (hg : ∀ᶠ t in atTop, |g t| ≤ C) :
    Tendsto (fun t : ℝ ↦ g t / t) atTop (𝓝 0) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (tendsto_const_nhds.div_atTop tendsto_id)
    (tendsto_const_nhds.div_atTop tendsto_id)
  · filter_upwards [hg, eventually_ge_atTop (0 : ℝ)] with t ht ht0
    exact div_le_div_of_nonneg_right (abs_le.mp ht).1 ht0
  · filter_upwards [hg, eventually_ge_atTop (0 : ℝ)] with t ht ht0
    exact div_le_div_of_nonneg_right (abs_le.mp ht).2 ht0

private theorem tendsto_verticalAverage_between_layers {F : ℝ → ℝ} {h : ℕ → ℝ} {L C : ℝ}
    (hmono : Monotone h) (hstep : ∀ n, h (n + 1) - h n ≤ 1)
    (hbracket : ∀ t : ℝ, 0 < t → ∃ n : ℕ, h n ≤ t ∧ t ≤ h (n + 1))
    (hF : ∀ a b : ℝ, a ≤ b → |F b - F a| ≤ C * (b - a)) (hC : 0 ≤ C)
    (hlim : Tendsto (fun n : ℕ ↦ F (h n) / h n) atTop (𝓝 L)) :
    Tendsto (fun t : ℝ ↦ F t / t) atTop (𝓝 L) := by
  let N (t : ℝ) : ℕ := if ht : 0 < t then (hbracket t ht).choose else 0
  have hn (t : ℝ) (ht : 0 < t) : h (N t) ≤ t ∧ t ≤ h (N t + 1) := by
    simpa only [N, dite_eq_left ht] using (hbracket t ht).choose_spec
  have hN : Tendsto N atTop atTop := by
    refine tendsto_atTop.2 (fun n ↦ ?_)
    filter_upwards [eventually_gt_atTop (max 0 (h (n + 1)))] with t ht
    have ht0 := (le_max_left _ _).trans_lt ht
    have hu := (hn t ht0).2
    by_contra! he
    have hs := hmono (show N t + 1 ≤ n + 1 by omega)
    exact (not_le_of_gt ((le_max_right _ _).trans_lt ht)) (hu.trans hs)
  have herr (t : ℝ) (ht : 0 < t) : t - h (N t) ≤ 1 := by
    linarith [(hn t ht).2, hstep (N t)]
  have hratio : Tendsto (fun t : ℝ ↦ h (N t) / t) atTop (𝓝 1) := by
    have hz : Tendsto (fun t : ℝ ↦ (t - h (N t)) / t) atTop (𝓝 0) := by
      apply div_atTop_zero_of_eventually_abs_le (C := 1)
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      rw [abs_of_nonneg (sub_nonneg.mpr (hn t ht).1)]
      exact herr t ht
    have h1 := (tendsto_const_nhds (x := (1 : ℝ))).sub hz
    rw [sub_zero] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    field_simp; ring
  have hbase := (hlim.comp hN).mul hratio
  rw [mul_one] at hbase
  have heb :
      Tendsto (fun t : ℝ ↦ (F t - F (h (N t))) / t) atTop (𝓝 0) := by
    apply div_atTop_zero_of_eventually_abs_le (C := C)
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    exact (hF (h (N t)) t (hn t ht).1).trans
      (mul_le_of_le_one_right hC (herr t ht))
  have hfinal := hbase.add heb
  rw [add_zero] at hfinal
  refine hfinal.congr' ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with t ht
  change F (h (N t)) / h (N t) * (h (N t) / t) +
    (F t - F (h (N t))) / t = F t / t
  have ht0 : 0 < t := by linarith
  have he : h (N t) ≠ 0 := by
    have := herr t ht0
    linarith
  field_simp; ring

/-- A single fixed stack has the predicted vertical average at arbitrary real endpoints
in both directions, simultaneously for all radii and real-valued count observables. -/
theorem exists_stack_verticalAverages_with_cofinal_words :
    ∃ ξ : ℤ → LayerType, HasCofinalLayerWords ξ ∧ ∀ (R : ℝ) (φ : ℕ → ℝ),
      Tendsto (fun t : ℝ ↦ (∫ z in 0..t, verticalCellObservable ξ R φ z) / t)
        atTop (𝓝 (meanSlabObservable R φ / meanGap)) ∧
      Tendsto (fun t : ℝ ↦ (∫ z in -t..0, verticalCellObservable ξ R φ z) / t)
        atTop (𝓝 (meanSlabObservable R φ / meanGap)) := by
  obtain ⟨ξ, hw, hξ⟩ := exists_stack_verticalAverages_at_layers_with_cofinal_words
  refine ⟨ξ, hw, fun R φ ↦ ?_⟩
  let f := verticalCellObservable ξ R φ
  have hf (a b : ℝ) : IntervalIntegrable f volume a b :=
    intervalIntegrable_verticalCellObservable ξ R φ a b
  obtain ⟨C, hC, hbound⟩ := verticalCellObservable_uniform_bound R φ
  have hnorm (a b : ℝ) (hab : a ≤ b) : |∫ z in a..b, f z| ≤ C * (b - a) := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const
      (f := f) (a := a) (b := b) (fun x _ ↦ hbound ξ x)
    simpa only [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hab)] using h
  have hmono := (cumHeight_strictMono ξ).monotone
  have h0 : cumHeight ξ 0 = 0 := cumReal_zero _
  constructor
  · apply tendsto_verticalAverage_between_layers (h := fun n ↦ cumHeight ξ (n : ℤ))
      (C := C) _ _ _ _ hC (hξ R φ).1
    · intro a b hab
      exact hmono (by exact_mod_cast hab)
    · intro n
      rw [Nat.cast_add, Nat.cast_one, cumHeight_succ, add_sub_cancel_left]
      exact layerHeight_le_one _
    · intro t ht
      obtain ⟨k, hk₁, hk₂⟩ := exists_bracketing_layer ξ t
      have hk : 0 ≤ k := by
        by_contra! h
        have hu := hmono (show k + 1 ≤ 0 by omega)
        rw [h0] at hu
        linarith
      refine ⟨k.toNat, ?_⟩
      simpa only [Int.toNat_of_nonneg hk, Nat.cast_add, Nat.cast_one] using (And.intro hk₁ hk₂)
    · intro a b hab
      change |(∫ z in 0..b, f z) - (∫ z in 0..a, f z)| ≤ C * (b - a)
      have h := intervalIntegral.integral_add_adjacent_intervals (hf 0 a) (hf a b)
      have he : (∫ z in 0..b, f z) - (∫ z in 0..a, f z) = ∫ z in a..b, f z := by linarith
      simpa only [he] using hnorm a b hab
  · have hl : Tendsto (fun n : ℕ ↦
      (∫ z in -(-cumHeight ξ (-(n : ℤ)))..0, f z) / (-cumHeight ξ (-(n : ℤ))))
      atTop (𝓝 (meanSlabObservable R φ / meanGap)) := by
      simpa only [neg_neg] using (hξ R φ).2
    apply tendsto_verticalAverage_between_layers (h := fun n ↦ -cumHeight ξ (-(n : ℤ)))
      (C := C) _ _ _ _ hC hl
    · intro a b hab
      have hc : (a : ℤ) ≤ (b : ℤ) := by exact_mod_cast hab
      exact neg_le_neg (hmono (neg_le_neg hc))
    · intro n
      have h := cumHeight_succ ξ (-((n + 1 : ℕ) : ℤ))
      rw [show -((n + 1 : ℕ) : ℤ) + 1 = -(n : ℤ) by omega] at h
      linarith [layerHeight_le_one (ξ (-((n + 1 : ℕ) : ℤ)))]
    · intro t ht
      obtain ⟨k, hk₁, hk₂⟩ := exists_bracketing_layer ξ (-t)
      have hk : k < 0 := by
        by_contra! h
        have hu := hmono h
        rw [h0] at hu
        linarith
      let n := (-k - 1).toNat
      have hn : -(n : ℤ) = k + 1 := by dsimp [n]; omega
      have hn' : -((n + 1 : ℕ) : ℤ) = k := by omega
      exact ⟨n, by rw [hn]; linarith, by rw [hn']; linarith⟩
    · intro a b hab
      change |(∫ z in -b..0, f z) - (∫ z in -a..0, f z)| ≤ C * (b - a)
      have h := intervalIntegral.integral_add_adjacent_intervals (hf (-b) (-a)) (hf (-a) 0)
      have he : (∫ z in -b..0, f z) - (∫ z in -a..0, f z) = ∫ z in -b.. -a, f z := by linarith
      have hn := hnorm (-b) (-a) (neg_le_neg hab)
      rw [show -a - -b = b - a by ring] at hn
      simpa only [he] using hn

end FiniteAffineJamming
