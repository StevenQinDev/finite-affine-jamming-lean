import FiniteAffineJamming.WindowMeasurability
import FiniteAffineJamming.FCCBasis
import FiniteAffineJamming.NonHyperuniformity
import Mathlib.Algebra.Module.ZLattice.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Horizontal integration of actual window counts

Averaging over a fundamental cell unfolds the horizontal lattice sum into a Lebesgue integral.
-/

open scoped ENNReal
open Matrix
open MeasureTheory
open MeasureTheory.Measure

noncomputable section

namespace FiniteAffineJamming

private def fccMatrix : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1 / Real.sqrt 2, 1 / Real.sqrt 2, 0;
     1 / Real.sqrt 2, 0, 1 / Real.sqrt 2;
     0, 1 / Real.sqrt 2, 1 / Real.sqrt 2]

private theorem fccMatrix_det : fccMatrix.det = - (1 / Real.sqrt 2) := by
  have hs : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.2 (by norm_num))
  rw [Matrix.det_fin_three]
  simp [fccMatrix]
  field_simp
  nlinarith [sq_sqrt_two]

/-- A real basis whose integer span is the horizontal FCC lattice. -/
def fccBasis : Module.Basis (Fin 3) ℝ (Fin 3 → ℝ) :=
  (Pi.basisFun ℝ (Fin 3)).map (Matrix.toLinearEquiv (Pi.basisFun ℝ (Fin 3)) fccMatrix
    (isUnit_iff_ne_zero.mpr (by rw [fccMatrix_det]; exact neg_ne_zero.mpr (one_div_ne_zero (by positivity)))))

private theorem fccBasis_apply (i j : Fin 3) : fccBasis i j = fccMatrix j i := by
  simp [fccBasis, Matrix.toLinearEquiv_apply, Matrix.toLin_eq_toLin']

/-- The horizontal FCC lattice as a subgroup of the real coordinate space. -/
def fccLattice : AddSubgroup (Fin 3 → ℝ) :=
  (Submodule.span ℤ (Set.range fccBasis)).toAddSubgroup

private def intCoordinates (m : HIdx) : Fin 3 → ℤ := ![m.1, m.2.1, m.2.2]

private def fccLatticeOf (m : HIdx) : fccLattice :=
  ⟨fccBasis.equivFun.symm (fun i ↦ (intCoordinates m i : ℝ)), by
    apply (fccBasis.mem_span_iff_repr_mem ℤ _).2
    intro i
    refine ⟨intCoordinates m i, ?_⟩
    change ((intCoordinates m i : ℤ) : ℝ) =
      fccBasis.repr (fccBasis.equivFun.symm (fun j ↦ (intCoordinates m j : ℝ))) i
    rw [← Module.Basis.equivFun_apply, LinearEquiv.apply_symm_apply]⟩

private theorem fccLatticeOf_bijective : Function.Bijective fccLatticeOf := by
  constructor
  · intro m n h
    have hreal : (fun i ↦ (intCoordinates m i : ℝ)) = fun i ↦ (intCoordinates n i : ℝ) :=
      fccBasis.equivFun.symm.injective (congrArg Subtype.val h)
    have hint (i : Fin 3) : intCoordinates m i = intCoordinates n i :=
      Int.cast_inj.mp (congrFun hreal i)
    exact Prod.ext (hint 0) (Prod.ext (hint 1) (hint 2))
  · intro x
    have hx := (fccBasis.mem_span_iff_repr_mem ℤ (x : Fin 3 → ℝ)).mp x.property
    choose z hz using hx
    refine ⟨(z 0, z 1, z 2), Subtype.ext (fccBasis.equivFun.injective ?_)⟩
    change fccBasis.equivFun (fccBasis.equivFun.symm
      (fun i ↦ (intCoordinates (z 0, z 1, z 2) i : ℝ))) = fccBasis.equivFun x
    rw [LinearEquiv.apply_symm_apply]
    ext i
    rw [Module.Basis.equivFun_apply]
    have hi : intCoordinates (z 0, z 1, z 2) i = z i := by fin_cases i <;> rfl
    rw [hi]
    exact hz i

/-- The label bijection between geometric FCC centers and the fundamental-domain lattice. -/
def fccLatticeEquiv : FCCPoint ≃ fccLattice :=
  (⟨fccToHIdx, hidxToFCC, hidxToFCC_right_inv, hidxToFCC_left_inv⟩ : FCCPoint ≃ HIdx).trans
    (Equiv.ofBijective fccLatticeOf fccLatticeOf_bijective)

instance : Countable fccLattice :=
    ((fccLatticeEquiv.symm.trans
      (⟨fccToHIdx, hidxToFCC, hidxToFCC_right_inv, hidxToFCC_left_inv⟩ : FCCPoint ≃ HIdx))).injective.countable

private theorem fccLatticeOf_coords (m : HIdx) :
    (fccLatticeOf m : Fin 3 → ℝ) = ![(basisEmbed3 m).1, (basisEmbed3 m).2.1,
      (basisEmbed3 m).2.2] := by
  change fccBasis.equivFun.symm (fun i ↦ (intCoordinates m i : ℝ)) = _
  rw [Module.Basis.equivFun_symm_apply, Fin.sum_univ_three]
  ext i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, fccBasis_apply]
  fin_cases i <;> simp [fccMatrix, intCoordinates, basisEmbed3, Int.cast_add] <;> ring

theorem fccLatticeEquiv_coords (p : FCCPoint) :
    (fccLatticeEquiv p : Fin 3 → ℝ) = ![(fccEmbed p).1, (fccEmbed p).2.1, (fccEmbed p).2.2] := by
  change (fccLatticeOf (fccToHIdx p) : Fin 3 → ℝ) = _
  rw [fccLatticeOf_coords]
  have h : basisEmbed3 (fccToHIdx p) = fccEmbed p := by
    calc
      _ = fccEmbed (hidxToFCC (fccToHIdx p)) := rfl
      _ = _ := congrArg fccEmbed (hidxToFCC_right_inv p)
  rw [h]

/-- The horizontal integration cell for the FCC lattice. -/
def fccCell : Set (Fin 3 → ℝ) := ZSpan.fundamentalDomain fccBasis

theorem volume_fccCell : volume fccCell = ENNReal.ofReal (1 / Real.sqrt 2) := by
  have hmat : Matrix.of fccBasis = fccMatrix.transpose := by
    ext i j
    exact fccBasis_apply i j
  rw [fccCell, ZSpan.volume_fundamentalDomain, hmat, Matrix.det_transpose, fccMatrix_det,
    abs_neg, abs_of_nonneg (by positivity)]

/-- Express the finite number of labels in the actual closed window as an indicator sum. -/
theorem discreteWindowCount_eq_tsum (ξ : ℤ → LayerType)
    (y : EuclideanSpace ℝ (Fin 4)) (R : ℝ) :
    (discreteWindowCount ξ y R : ℝ≥0∞) =
      ∑' p : ℤ × FCCPoint, (windowIndices ξ y R).indicator (fun _ ↦ (1 : ℝ≥0∞)) p := by
  rw [← tsum_subtype, ENNReal.tsum_set_one,
    (windowIndices_finite ξ y R).encard_eq_coe]
  rfl

/-- Integrating a sum over lattice translates on one cell recovers the integral on the
whole space. The statement uses a nonnegative integrand, so it also applies to empty
and zero-volume slices without requiring any finiteness hypotheses. -/
theorem lintegral_periodized {E : Type*} [AddCommGroup E] [MeasurableSpace E]
    [MeasurableAdd E] (L : AddSubgroup E) [Countable L]
    {D : Set E} {μ : Measure E} [IsAddLeftInvariant μ]
    (hD : IsAddFundamentalDomain L D μ)
    {f : E → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ x in D, ∑' g : L, f ((g : E) + x) ∂μ) = ∫⁻ x, f x ∂μ := by
  rw [lintegral_tsum]
  · exact (hD.lintegral_eq_tsum'' f).symm
  · intro g
    exact (hf.comp (measurable_id.const_add _)).aemeasurable

/-- A window center written as three horizontal coordinates and one height. -/
def windowCenterAt (x : Fin 3 → ℝ) (t : ℝ) : EuclideanSpace ℝ (Fin 4) :=
  toEuclidean4 (x 0, x 1, x 2, t)

/-- The horizontal cross section of the closed window, expressed in coordinates relative
to a point of the layer at height `z`. Negative radii and missed layers give empty sets. -/
def windowSlice (s : Fin 3 → ℝ) (z t R : ℝ) : Set (Fin 3 → ℝ) :=
  {x | 0 ≤ R ∧ (x 0 - s 0) ^ 2 + (x 1 - s 1) ^ 2 + (x 2 - s 2) ^ 2 +
    (z - t) ^ 2 ≤ R ^ 2}

theorem measurableSet_windowSlice (s : Fin 3 → ℝ) (z t R : ℝ) :
    MeasurableSet (windowSlice s z t R) := by
  by_cases hr : 0 ≤ R
  · simp only [windowSlice, hr, true_and]
    apply IsClosed.measurableSet
    exact isClosed_le (by fun_prop) continuous_const
  · simp [windowSlice, hr]

private def fccLayerShift (ξ : ℤ → LayerType) (n : ℤ) : Fin 3 → ℝ :=
  let s := cumShift ξ n
  ![s.1, s.2.1, s.2.2]

private theorem windowIndices_iff_mem_slice (ξ : ℤ → LayerType) (n : ℤ) (p : FCCPoint)
    (x : Fin 3 → ℝ) (t R : ℝ) :
    (n, p) ∈ windowIndices ξ (windowCenterAt x t) R ↔
      -(fccLatticeEquiv p : Fin 3 → ℝ) + x ∈
        windowSlice (fccLayerShift ξ n) (cumHeight ξ n) t R := by
  change dist (toEuclidean4 (sphereCenter ξ n p)) (windowCenterAt x t) ≤ R ↔ _
  have h := dist_nonneg (x := toEuclidean4 (sphereCenter ξ n p)) (y := windowCenterAt x t)
  by_cases hr : 0 ≤ R
  · rw [← sq_le_sq₀ h hr, windowCenterAt, toEuclidean4_dist_sq]
    simp [windowSlice, hr, fccLatticeEquiv_coords, fccLayerShift, distSq4, sphereCenter,
      Matrix.vecHead, Matrix.vecTail]
    exact (congrArg (· ≤ R ^ 2) (by ring : _ = _)).to_iff
  · simp [windowSlice, hr, show ¬ dist (toEuclidean4 (sphereCenter ξ n p))
      (windowCenterAt x t) ≤ R from fun hle ↦ hr (h.trans hle)]

/-- The integral over one FCC cell of the actual four-dimensional window count
equals the sum of the horizontal section volumes of the included layers. -/
theorem lintegral_discreteWindowCount_fccCell (ξ : ℤ → LayerType) (t R : ℝ) :
    (∫⁻ x in fccCell, (discreteWindowCount ξ (windowCenterAt x t) R : ℝ≥0∞)) =
      ∑' n : ℤ, volume (windowSlice (fccLayerShift ξ n) (cumHeight ξ n) t R) := by
  classical
  let slice (n : ℤ) := windowSlice (fccLayerShift ξ n) (cumHeight ξ n) t R
  let f (n : ℤ) := (slice n).indicator (fun _ ↦ (1 : ℝ≥0∞))
  let e : FCCPoint ≃ fccLattice := fccLatticeEquiv.trans (Equiv.neg _)
  have hf (n : ℤ) : Measurable (f n) :=
    measurable_const.indicator (measurableSet_windowSlice _ _ _ _)
  have hc (x : Fin 3 → ℝ) :
      (discreteWindowCount ξ (windowCenterAt x t) R : ℝ≥0∞) =
        ∑' n : ℤ, ∑' g : fccLattice, f n ((g : Fin 3 → ℝ) + x) := by
    rw [discreteWindowCount_eq_tsum, tsum_prod']
    apply tsum_congr
    intro n
    rw [← e.tsum_eq]
    apply tsum_congr
    intro p
    simp only [f, Set.indicator, windowIndices_iff_mem_slice]
    rfl
  simp only [hc]
  rw [lintegral_tsum]
  · apply tsum_congr
    intro n
    unfold fccCell
    rw [lintegral_periodized fccLattice (ZSpan.isAddFundamentalDomain' fccBasis volume) (hf n)]
    exact lintegral_indicator_one (measurableSet_windowSlice _ _ _ _)
  · intro n
    exact (Measurable.tsum fun g : fccLattice ↦ (hf n).comp (measurable_id.const_add
      (g : Fin 3 → ℝ))).aemeasurable

/-- Exact section volume, including an empty slice or a slice of radius zero. -/
theorem volume_windowSlice (s : Fin 3 → ℝ) (z t : ℝ) {R : ℝ} (hR : 0 ≤ R) :
    volume (windowSlice s z t R) =
      ENNReal.ofReal ((Real.pi * 4 / 3) * ballSliceRaw R (z - t + R)) := by
  let q := R ^ 2 - (z - t) ^ 2
  have hw : ballSliceRaw R (z - t + R) = max 0 q * Real.sqrt (max 0 q) := by
    simp [ballSliceRaw, q]
  by_cases hq : 0 ≤ q
  · have hs : windowSlice s z t R =
        (WithLp.toLp 2) ⁻¹' Metric.closedBall (WithLp.toLp 2 s) (Real.sqrt q) := by
      ext x
      change (0 ≤ R ∧ _ ≤ R ^ 2) ↔
        dist (WithLp.toLp 2 x) (WithLp.toLp 2 s) ≤ Real.sqrt q
      rw [← sq_le_sq₀ dist_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt hq,
        EuclideanSpace.dist_sq_eq, Fin.sum_univ_three]
      simp only [hR, true_and, Real.dist_eq, sq_abs]
      change _ + (z - t) ^ 2 ≤ R ^ 2 ↔ _ ≤ q
      unfold q
      constructor <;> intro h <;> linarith only [h]
    rw [hs, (PiLp.volume_preserving_toLp (Fin 3)).measure_preimage
      measurableSet_closedBall.nullMeasurableSet, EuclideanSpace.volume_closedBall_fin_three,
      hw, max_eq_right hq, ← ENNReal.ofReal_pow (Real.sqrt_nonneg _),
      ← ENNReal.ofReal_mul (by positivity : 0 ≤ Real.sqrt q ^ 3)]
    congr 1
    calc
      Real.sqrt q ^ 3 * (Real.pi * 4 / 3) =
        (Real.pi * 4 / 3) * (Real.sqrt q ^ 2 * Real.sqrt q) := by ring
      _ = _ := by rw [Real.sq_sqrt hq]
  · have he : windowSlice s z t R = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro x hx
      have hv := hx.2
      have hn := lt_of_not_ge hq
      dsimp [q] at hn
      nlinarith only [hv, hn, sq_nonneg (x 0 - s 0), sq_nonneg (x 1 - s 1),
        sq_nonneg (x 2 - s 2)]
    simp [he, hw, max_eq_left (le_of_not_ge hq)]

/-- The normalized horizontal mean of the actual count is the FCC slice sum with
the same prefactor used in the anchored variance theorem. -/
theorem normalized_lintegral_discreteWindowCount_fccCell (ξ : ℤ → LayerType)
    (t : ℝ) {R : ℝ} (hR : 0 ≤ R) :
    ENNReal.ofReal (Real.sqrt 2) *
        (∫⁻ x in fccCell, (discreteWindowCount ξ (windowCenterAt x t) R : ℝ≥0∞)) =
      ∑' n : ℤ, ENNReal.ofReal (sectionConst * ballSliceRaw R (cumHeight ξ n - t + R)) := by
  rw [lintegral_discreteWindowCount_fccCell, ← ENNReal.tsum_mul_left]
  apply tsum_congr
  intro n
  rw [volume_windowSlice _ _ _ hR, ← ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
  congr 1
  unfold sectionConst
  ring

end FiniteAffineJamming
