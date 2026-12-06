import FiniteAffineJamming.ResidualVariance

/-!
# Actual count moments on one FCC cell

The horizontal cell is equipped with its normalized Lebesgue measure. The centered
second moment of the actual count dominates the squared deviation of its horizontal mean.
-/

open scoped ENNReal
open MeasureTheory

noncomputable section

namespace FiniteAffineJamming

/-- The normalized Lebesgue measure of the horizontal FCC cell. -/
def fccCellProbability : Measure (Fin 3 → ℝ) :=
  ENNReal.ofReal (Real.sqrt 2) • volume.restrict fccCell

instance : IsProbabilityMeasure fccCellProbability where
  measure_univ := by
    rw [fccCellProbability, smul_apply, Measure.restrict_apply MeasurableSet.univ,
      Set.univ_inter, volume_fccCell, smul_eq_mul, ← ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
    rw [one_div, mul_inv_cancel₀ sqrt_two_ne_zero, ENNReal.ofReal_one]

theorem continuous_windowCenterAt_joint :
    Continuous (fun xt : (Fin 3 → ℝ) × ℝ ↦ windowCenterAt xt.1 xt.2) := by
  apply (PiLp.continuous_toLp 2 (fun _ : Fin 4 ↦ ℝ)).comp
  apply continuous_pi
  intro i
  fin_cases i
  · exact (continuous_apply (A := fun _ : Fin 3 ↦ ℝ) 0).comp continuous_fst
  · exact (continuous_apply (A := fun _ : Fin 3 ↦ ℝ) 1).comp continuous_fst
  · exact (continuous_apply (A := fun _ : Fin 3 ↦ ℝ) 2).comp continuous_fst
  · exact continuous_snd

theorem continuous_windowCenterAt (t : ℝ) :
    Continuous (fun x : Fin 3 → ℝ ↦ windowCenterAt x t) :=
  continuous_windowCenterAt_joint.comp (continuous_id.prodMk continuous_const)

/-- Uniform boundedness of counts on a horizontal cell and a compact interval of heights. -/
theorem bounded_count_on_fccCell_compact (ξ : ℤ → LayerType) {K : Set ℝ}
    (hK : IsCompact K) (R : ℝ) :
    ∃ M : ℕ, ∀ x ∈ fccCell, ∀ t ∈ K, discreteWindowCount ξ (windowCenterAt x t) R ≤ M := by
  have hcompact := (fccBasis.parallelepiped.isCompact.prod hK).image continuous_windowCenterAt_joint
  obtain ⟨D, hD⟩ := hcompact.isBounded.exists_norm_le
  refine ⟨discreteWindowCount ξ 0 (R + D), ?_⟩
  intro x hx t ht
  have hb : ‖windowCenterAt x t‖ ≤ D :=
    hD _ ⟨(x, t), ⟨ZSpan.fundamentalDomain_subset_parallelepiped fccBasis hx, ht⟩, rfl⟩
  apply Set.ncard_le_ncard _ (windowIndices_finite ξ 0 (R + D))
  intro p hp
  have hp' := Metric.mem_closedBall.mp hp
  apply Metric.mem_closedBall.mpr
  have htri := dist_triangle (toEuclidean4 (sphereCenter ξ p.1 p.2)) (windowCenterAt x t) 0
  have hb' : dist (windowCenterAt x t) 0 ≤ D := by simpa only [dist_zero_right] using hb
  exact htri.trans (add_le_add hp' hb')

private theorem bounded_count_on_fccCell (ξ : ℤ → LayerType) (t R : ℝ) :
    ∃ M : ℕ, ∀ x ∈ fccCell, discreteWindowCount ξ (windowCenterAt x t) R ≤ M := by
  obtain ⟨M, hM⟩ := bounded_count_on_fccCell_compact ξ (isCompact_singleton (x := t)) R
  exact ⟨M, fun x hx ↦ hM x hx t rfl⟩

private theorem measurable_realWindowCount (ξ : ℤ → LayerType) (t R : ℝ) :
    Measurable (fun x : Fin 3 → ℝ ↦ (discreteWindowCount ξ (windowCenterAt x t) R : ℝ)) := by
  have hN : Measurable (fun x : Fin 3 → ℝ ↦ discreteWindowCount ξ (windowCenterAt x t) R) :=
    measurable_discreteWindowCount_joint measurable_const
      (continuous_windowCenterAt t).measurable measurable_const
  exact (measurable_of_countable (fun n : ℕ ↦ (n : ℝ))).comp hN

theorem ae_mem_fccCell : ∀ᵐ x ∂fccCellProbability, x ∈ fccCell := by
  exact Measure.ae_smul_measure (ae_restrict_mem (ZSpan.fundamentalDomain_measurableSet fccBasis)) _

theorem integrable_realWindowCount (ξ : ℤ → LayerType) (t R : ℝ) :
    Integrable (fun x : Fin 3 → ℝ ↦ (discreteWindowCount ξ (windowCenterAt x t) R : ℝ))
      fccCellProbability := by
  obtain ⟨M, hM⟩ := bounded_count_on_fccCell ξ t R
  apply (integrable_const (M : ℝ)).mono' (measurable_realWindowCount ξ t R).aestronglyMeasurable
  filter_upwards [ae_mem_fccCell] with x hx
  rw [Real.norm_of_nonneg (by positivity)]
  exact_mod_cast hM x hx

theorem integrable_centeredWindowCount_sq (ξ : ℤ → LayerType) (t R m : ℝ) :
    Integrable (fun x : Fin 3 → ℝ ↦ ((discreteWindowCount ξ (windowCenterAt x t) R : ℝ) - m) ^ 2)
      fccCellProbability := by
  obtain ⟨M, hM⟩ := bounded_count_on_fccCell ξ t R
  apply (integrable_const (((M : ℝ) + |m|) ^ 2)).mono'
    (((measurable_realWindowCount ξ t R).sub measurable_const).pow_const 2).aestronglyMeasurable
  filter_upwards [ae_mem_fccCell] with x hx
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  change ((discreteWindowCount ξ (windowCenterAt x t) R : ℝ) - m) ^ 2 ≤ _
  rw [← sq_abs ((discreteWindowCount ξ (windowCenterAt x t) R : ℝ) - m)]
  apply (sq_le_sq₀ (abs_nonneg _) (by positivity)).mpr
  calc
    _ ≤ |(discreteWindowCount ξ (windowCenterAt x t) R : ℝ)| + |m| := abs_sub _ _
    _ ≤ _ := by
      rw [abs_of_nonneg (by positivity)]
      have hcast : (discreteWindowCount ξ (windowCenterAt x t) R : ℝ) ≤ M := by
        exact_mod_cast hM x hx
      exact add_le_add hcast le_rfl

/-- The residual slice formula, interpreted as the real expectation of the count. -/
theorem integral_count_eq_residualWindowLayerSum (ξ : ℤ → LayerType) {R d : ℝ}
    (hR : 0 ≤ R) (hd : 0 ≤ d) (hdGap : d ≤ layerHeight (ξ (-1)))
    (ω : Hypercube (horizonN R))
    (hξ : ∀ k : Fin (horizonN R), ξ (k.val : ℤ) = layerTypeOfBit (ω k)) :
    (∫ x, (discreteWindowCount ξ (windowCenterAt x (R - d)) R : ℝ) ∂fccCellProbability) =
      residualWindowLayerSum (horizonN R) R d ω := by
  have hpos := sectionConst_pos
  have hsum : 0 ≤ residualWindowLayerSum (horizonN R) R d ω := by
    unfold residualWindowLayerSum
    exact mul_nonneg hpos.le (Finset.sum_nonneg fun k _ ↦ by unfold ballSliceRaw; positivity)
  rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun _ ↦ Nat.cast_nonneg _)
    (measurable_realWindowCount ξ (R - d) R).aestronglyMeasurable]
  simp only [ENNReal.ofReal_natCast]
  rw [fccCellProbability, lintegral_smul_measure, smul_eq_mul,
    normalized_count_eq_residualWindowLayerSum ξ hR hd hdGap ω hξ,
    ENNReal.toReal_ofReal hsum]

theorem sq_integral_le_integral_sq {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsProbabilityMeasure μ] {f : α → ℝ}
    (hf : Integrable f μ) (hfs : Integrable (fun x ↦ f x ^ 2) μ) :
    (∫ x, f x ∂μ) ^ 2 ≤ ∫ x, f x ^ 2 ∂μ := by
  let a := ∫ x, f x ∂μ
  have hnonneg : 0 ≤ ∫ x, (f x - a) ^ 2 ∂μ :=
    integral_nonneg fun x ↦ sq_nonneg (f x - a)
  have heq : (fun x ↦ (f x - a) ^ 2) = fun x ↦ f x ^ 2 - (2 * a) * f x + a ^ 2 := by
    ext x
    ring
  rw [heq] at hnonneg
  let g : α → ℝ := fun x ↦ f x ^ 2
  let h : α → ℝ := fun x ↦ (2 * a) * f x
  let k : α → ℝ := fun _ ↦ a ^ 2
  have hg : Integrable g μ := hfs
  have hh : Integrable h μ := hf.const_mul _
  have hk : Integrable k μ := integrable_const _
  change 0 ≤ ∫ x, g x - h x + k x ∂μ at hnonneg
  have hadd := integral_add (hg.sub hh) hk
  simp only [Pi.sub_apply] at hadd
  rw [hadd, integral_sub hg hh] at hnonneg
  dsimp only [k, h] at hnonneg
  rw [integral_const_mul, integral_const] at hnonneg
  simp only [measureReal_def, measure_univ, ENNReal.toReal_one, one_smul] at hnonneg
  change 0 ≤ (∫ x, f x ^ 2 ∂μ) - (2 * a) * a + a ^ 2 at hnonneg
  change a ^ 2 ≤ _
  nlinarith

/-- For every reference value, the actual squared count fluctuation averaged over a cell
dominates the squared fluctuation of the residual slice sum. -/
theorem residualWindowLayerSum_sq_le_actual_cell_secondMoment (ξ : ℤ → LayerType)
    {R d : ℝ} (hR : 0 ≤ R) (hd : 0 ≤ d) (hdGap : d ≤ layerHeight (ξ (-1)))
    (ω : Hypercube (horizonN R))
    (hξ : ∀ k : Fin (horizonN R), ξ (k.val : ℤ) = layerTypeOfBit (ω k)) (m : ℝ) :
    (residualWindowLayerSum (horizonN R) R d ω - m) ^ 2 ≤
      ∫ x, ((discreteWindowCount ξ (windowCenterAt x (R - d)) R : ℝ) - m) ^ 2
        ∂fccCellProbability := by
  let f := fun x : Fin 3 → ℝ ↦ (discreteWindowCount ξ (windowCenterAt x (R - d)) R : ℝ)
  have hf : Integrable f fccCellProbability := integrable_realWindowCount ξ _ _
  have hs := sq_integral_le_integral_sq (hf.sub (integrable_const m))
    (integrable_centeredWindowCount_sq ξ (R - d) R m)
  simp only [Pi.sub_apply] at hs
  rw [integral_sub hf (integrable_const m), integral_const] at hs
  simp only [measureReal_def, measure_univ, ENNReal.toReal_one, one_smul] at hs
  rw [← integral_count_eq_residualWindowLayerSum ξ hR hd hdGap ω hξ]
  exact hs

end FiniteAffineJamming
