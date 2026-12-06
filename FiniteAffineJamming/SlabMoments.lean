import FiniteAffineJamming.SlabLocality
import FiniteAffineJamming.HorizontalMoments

/-!
# Actual finite-word moments in a slab

The integral of a count observable over one horizontal cell and the residual gap is a bounded
local observable on the finite T/O word. This is the quantity that word frequencies average.
-/

open MeasureTheory

noncomputable section

namespace FiniteAffineJamming

/-- Horizontal average of a function of the actual count, with the lower tip at `-d`. -/
def slabCellObservable (ξ : ℤ → LayerType) (R : ℝ) (φ : ℕ → ℝ) (d : ℝ) : ℝ :=
  ∫ x, φ (discreteWindowCount ξ (windowCenterAt x (R - d)) R) ∂fccCellProbability

/-- Integral of the horizontal observable over the full preceding gap. -/
def slabObservable (ξ : ℤ → LayerType) (R : ℝ) (φ : ℕ → ℝ) : ℝ :=
  ∫ d in 0..layerHeight (ξ (-1)), slabCellObservable ξ R φ d

theorem measurable_slabCellObservable (ξ : ℤ → LayerType) (R : ℝ) (φ : ℕ → ℝ) :
    Measurable (slabCellObservable ξ R φ) := by
  have hy : Measurable (fun dx : ℝ × (Fin 3 → ℝ) ↦ windowCenterAt dx.2 (R - dx.1)) :=
    continuous_windowCenterAt_joint.measurable.comp (measurable_snd.prodMk
      (measurable_const.sub measurable_fst))
  have hN := measurable_discreteWindowCount_joint (ξ := fun _ ↦ ξ) (R := fun _ ↦ R)
    measurable_const hy measurable_const
  exact ((measurable_of_countable φ).comp hN).stronglyMeasurable.integral_prod_right'.measurable

theorem intervalIntegrable_slabCellObservable (ξ : ℤ → LayerType) (R : ℝ) (φ : ℕ → ℝ) :
    IntervalIntegrable (slabCellObservable ξ R φ) volume 0 (layerHeight (ξ (-1))) := by
  let h := layerHeight (ξ (-1))
  have hh : 0 ≤ h := (layerHeight_pos _).le
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hh]
  obtain ⟨M, hM⟩ := bounded_count_on_fccCell_compact ξ
    (isCompact_Icc (a := R - h) (b := R)) R
  let C := ∑ k ∈ Finset.range (M + 1), ‖φ k‖
  apply (integrable_const C).mono' (measurable_slabCellObservable ξ R φ).aestronglyMeasurable
  filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioc] with d hd
  unfold slabCellObservable
  have hb : ∀ᵐ x ∂fccCellProbability, ‖φ
      (discreteWindowCount ξ (windowCenterAt x (R - d)) R)‖ ≤ C := by
    filter_upwards [ae_mem_fccCell] with x hx
    have ht : R - d ∈ Set.Icc (R - h) R := ⟨by linarith [hd.2], sub_le_self _ hd.1.le⟩
    exact Finset.single_le_sum (fun k _ ↦ norm_nonneg (φ k))
      (Finset.mem_range.mpr (Nat.lt_succ_of_le (hM x hx (R - d) ht)))
  simpa only [measureReal_def, measure_univ, ENNReal.toReal_one, mul_one] using
    norm_integral_le_of_norm_le_const hb

/-- All slab observables computed from actual counts are determined by the finite slab word. -/
theorem slabObservable_eq_of_slabWord (ξ η : ℤ → LayerType) (R : ℝ) (φ : ℕ → ℝ)
    (h : ∀ i : ℤ, -1 ≤ i → i < (horizonN R : ℤ) → ξ i = η i) :
    slabObservable ξ R φ = slabObservable η R φ := by
  have hp := h (-1) le_rfl (by omega)
  unfold slabObservable
  rw [← hp]
  apply intervalIntegral.integral_congr
  intro d hd
  rw [Set.uIcc_of_le (layerHeight_pos _).le] at hd
  unfold slabCellObservable
  exact integral_congr_ae (.of_forall fun x ↦ congrArg φ
    (discreteWindowCount_eq_of_slabWord ξ η hd.1 hd.2 h x))

/-- Complete the finite slab word arbitrarily outside the indices it determines. -/
def slabWordStack {N : ℕ} (t : LayerType) (ω : Hypercube N) (i : ℤ) : LayerType :=
  if i = -1 then t
  else if hi : 0 ≤ i ∧ i.toNat < N then layerTypeOfBit (ω ⟨i.toNat, hi.2⟩)
  else .O

@[simp] theorem slabWordStack_prev {N : ℕ} (t : LayerType) (ω : Hypercube N) :
    slabWordStack t ω (-1) = t := by simp [slabWordStack]

@[simp] theorem slabWordStack_forward {N : ℕ} (t : LayerType) (ω : Hypercube N) (k : Fin N) :
    slabWordStack t ω (k.val : ℤ) = layerTypeOfBit (ω k) := by
  have hk : (k.val : ℤ) ≠ -1 := by omega
  simp [slabWordStack, hk, k.isLt]

/-- Reduce a slab integral in an arbitrary stack to its finite-word representative. -/
theorem slabObservable_eq_slabWordStack (ξ : ℤ → LayerType) (R : ℝ) (φ : ℕ → ℝ)
    (ω : Hypercube (horizonN R))
    (hξ : ∀ k : Fin (horizonN R), ξ (k.val : ℤ) = layerTypeOfBit (ω k)) :
    slabObservable ξ R φ = slabObservable (slabWordStack (ξ (-1)) ω) R φ := by
  apply slabObservable_eq_of_slabWord
  intro i h₁ h₂
  by_cases hi : i = -1
  · subst i
    rw [slabWordStack_prev]
  · let k : Fin (horizonN R) := ⟨i.toNat, by omega⟩
    have hki : (k.val : ℤ) = i := Int.toNat_of_nonneg (by omega)
    rw [← hki, slabWordStack_forward, hξ]

/-- Finite roof-marginal centered second moment of the actual count observable. -/
def roofActualCenteredSecondMoment (R m : ℝ) : ℝ :=
  let N := horizonN R
  let φ : ℕ → ℝ := fun n ↦ ((n : ℝ) - m) ^ 2
  (bernoulliMean N (fun ω ↦ slabObservable (slabWordStack .T ω) R φ) +
   bernoulliMean N (fun ω ↦ slabObservable (slabWordStack .O ω) R φ)) / (2 * meanGap)

theorem roofSliceCenteredSecondMoment_le_actual (R m : ℝ) (hR : 0 ≤ R) :
    roofSliceCenteredSecondMoment R m ≤ roofActualCenteredSecondMoment R m := by
  let N := horizonN R
  let φ : ℕ → ℝ := fun n ↦ ((n : ℝ) - m) ^ 2
  let g (ω : Hypercube N) (d : ℝ) := (residualWindowLayerSum N R d ω - m) ^ 2
  have hg (ω : Hypercube N) : Continuous (g ω) :=
    ((continuous_residualWindowLayerSum N R ω).sub continuous_const).pow 2
  have hbound (t : LayerType) :
      (∫ d in 0..layerHeight t, bernoulliMean N (fun ω ↦ g ω d)) ≤
        bernoulliMean N (fun ω ↦ slabObservable (slabWordStack t ω) R φ) := by
    conv_lhs =>
      unfold bernoulliMean
      rw [intervalIntegral.integral_div, intervalIntegral.integral_finsetSum
        (fun ω _ ↦ (hg ω).intervalIntegrable _ _)]
    change bernoulliMean N (fun ω ↦ ∫ d in 0..layerHeight t, g ω d) ≤ _
    apply bernoulliMean_mono
    intro ω
    have ha := intervalIntegrable_slabCellObservable (slabWordStack t ω) R φ
    rw [slabWordStack_prev] at ha
    unfold slabObservable
    rw [slabWordStack_prev]
    apply intervalIntegral.integral_mono_on (layerHeight_pos t).le
      ((hg ω).intervalIntegrable _ _) ha
    intro d hd
    have hd' : d ≤ layerHeight (slabWordStack t ω (-1)) := by simpa using hd.2
    exact residualWindowLayerSum_sq_le_actual_cell_secondMoment
      (slabWordStack t ω) hR hd.1 hd' ω (slabWordStack_forward t ω) m
  exact div_le_div_of_nonneg_right (add_le_add (hbound .T) (hbound .O))
    (mul_nonneg (by norm_num) meanGap_pos.le)

/-- The finite roof law on actual sphere counts retains the order-`R^7` lower bound. -/
theorem roofActualCenteredSecondMoment_ge_R7 :
    ∃ c R₀ : ℝ, 0 < c ∧ 4 ≤ R₀ ∧ ∀ R, R₀ ≤ R → ∀ m,
      c * R ^ 7 ≤ roofActualCenteredSecondMoment R m := by
  obtain ⟨c, R₀, hc, h₀, h⟩ := roofSliceCenteredSecondMoment_ge_R7
  exact ⟨c, R₀, hc, h₀, fun R hR m ↦
    (h R hR m).trans (roofSliceCenteredSecondMoment_le_actual R m (by linarith))⟩

end FiniteAffineJamming
